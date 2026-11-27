"""Expected EIP-712 values per case of vectors/cases.json, computed by eth-account.

Prints one JSON object {case: {encodeType, typeHash, domainSeparator, hashStruct, digest}}.
"""
from __future__ import annotations

import json
import sys

from eth_account._utils.encode_typed_data.encoding_and_hashing import (
    encode_type, hash_domain, hash_struct, hash_type)
from eth_account.messages import _hash_eip191_message, encode_typed_data


def convert(types: dict, typ: str, value):
    """JSON value -> what eth-account takes: ints for (u)intN."""
    if typ.endswith("]"):
        inner = typ[: typ.rindex("[")]
        return [convert(types, inner, v) for v in value]
    if typ in types:
        return {m["name"]: convert(types, m["type"], value[m["name"]]) for m in types[typ]}
    if typ.startswith(("uint", "int")):
        return int(value)
    return value


def main() -> int:
    cases = json.load(open(sys.argv[1]))
    out = {}
    for c in cases:
        types = c["types"]
        domain = convert(types, "EIP712Domain", c["domain"])
        message = convert(types, c["primaryType"], c["message"])
        msg_types = {k: v for k, v in types.items() if k != "EIP712Domain"}
        signable = encode_typed_data(full_message={
            "types": types, "primaryType": c["primaryType"], "domain": domain, "message": message})
        out[c["name"]] = {
            "encodeType": encode_type(c["primaryType"], msg_types),
            "typeHash": "0x" + hash_type(c["primaryType"], msg_types).hex(),
            "domainSeparator": "0x" + hash_domain(domain).hex(),
            "hashStruct": "0x" + hash_struct(c["primaryType"], msg_types, message).hex(),
            "digest": "0x" + _hash_eip191_message(signable).hex(),
        }
    json.dump(out, sys.stdout, indent=1, sort_keys=True)
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
