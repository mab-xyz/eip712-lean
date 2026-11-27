// Expected EIP-712 values per case of vectors/cases.json, computed by viem.
// Prints one JSON object {case: {domainSeparator, hashStruct, digest}}.
import { readFileSync } from "node:fs";
import { hashDomain, hashStruct, hashTypedData } from "viem";

function convert(types, typ, value) {
  if (typ.endsWith("]")) {
    const inner = typ.slice(0, typ.lastIndexOf("["));
    return value.map((v) => convert(types, inner, v));
  }
  if (typ in types) {
    return Object.fromEntries(types[typ].map((m) => [m.name, convert(types, m.type, value[m.name])]));
  }
  if (typ.startsWith("uint") || typ.startsWith("int")) return BigInt(value);
  return value;
}

const cases = JSON.parse(readFileSync(process.argv[2], "utf8"));
const out = {};
for (const c of cases) {
  const types = c.types;
  const domain = convert(types, "EIP712Domain", c.domain);
  const message = convert(types, c.primaryType, c.message);
  out[c.name] = {
    domainSeparator: hashDomain({ domain, types }),
    hashStruct: hashStruct({ data: message, primaryType: c.primaryType, types }),
    digest: hashTypedData({ domain, types, primaryType: c.primaryType, message }),
  };
}
const sorted = Object.fromEntries(Object.keys(out).sort().map((k) => [k, out[k]]));
console.log(JSON.stringify(sorted, null, 1));
