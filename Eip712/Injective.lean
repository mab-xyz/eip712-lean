import Eip712.Names

/-!
# The encoding is injective, up to a Keccak-256 collision

`digest_inj`: two well-typed (domain, message) pairs with the same digest have the same domain,
the same primary type (same name and same `encodeType`, hence the same definitions of every
struct type involved) and the same field values, unless keccak256 has a collision. The type
definitions on the two sides may differ in struct types the message does not use.
-/

namespace Eip712

open Contracts.ProofKit

mutual
/-- `v` is a value of type `t`: `uintN`, `intN` and `address` in range, `bytesN` of `N` bytes,
fixed arrays of their length, structs with one value per member. -/
def HasType (defs : Types) : Ty → Val → Prop
  | .uint n, .uint v => n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256 ∧ v < 2 ^ n
  | .int n, .int v => n % 8 = 0 ∧ 8 ≤ n ∧ n ≤ 256 ∧ -(2 ^ (n - 1) : Int) ≤ v ∧ v < 2 ^ (n - 1)
  | .bool, .bool _ => True
  | .address, .address a => a < 2 ^ 160
  | .fixedBytes n, .fixedBytes b => 1 ≤ n ∧ n ≤ 32 ∧ b.length = n
  | .bytes, .bytes _ => True
  | .string, .string _ => True
  | .array t len, .array vs => (∀ k, len = some k → vs.length = k) ∧ ElemsHave defs t vs
  | .struct n, .struct fs => structName n = true ∧ FieldsHave defs (defs.members n) fs
  | _, _ => False

def ElemsHave (defs : Types) (t : Ty) : List Val → Prop
  | [] => True
  | v :: vs => HasType defs t v ∧ ElemsHave defs t vs

def FieldsHave (defs : Types) : List Member → List Val → Prop
  | [], [] => True
  | m :: ms, v :: vs => HasType defs m.type v ∧ FieldsHave defs ms vs
  | _, _ => False
end

/-! ## Each encoded member is one word -/

mutual
theorem encodeValue_length {defs : Types} : ∀ {t : Ty} {v : Val}, HasType defs t v →
    (encodeValue defs t v).length = 32
  | .uint _, .uint _, _ | .int _, .int _, _ | .bool, .bool _, _ | .address, .address _, _
  | .bytes, .bytes _, _ | .string, .string _, _ | .array _ _, .array _, _
  | .struct _, .struct _, _ => by simp [encodeValue]
  | .fixedBytes n, .fixedBytes b, h => by
      simp only [HasType] at h
      simp [encodeValue]; omega
end

theorem encodeElems_length {defs : Types} {t : Ty} : ∀ {vs : List Val}, ElemsHave defs t vs →
    (encodeElems defs t vs).length = 32 * vs.length
  | [], _ => by simp [encodeElems]
  | v :: vs, h => by
      simp only [ElemsHave] at h
      simp [encodeElems, encodeValue_length h.1, encodeElems_length h.2]; ring

theorem encodeFields_length {defs : Types} : ∀ {ms : List Member} {vs : List Val},
    FieldsHave defs ms vs → (encodeFields defs ms vs).length = 32 * ms.length
  | [], [], _ => by simp [encodeFields]
  | m :: ms, v :: vs, h => by
      simp only [FieldsHave] at h
      simp [encodeFields, encodeValue_length h.1, encodeFields_length h.2]; ring
  | [], _ :: _, h | _ :: _, [], h => by simp [FieldsHave] at h

/-! ## Two's complement -/

theorem twos_lt (v : Int) : twos v < 2 ^ 256 := by
  unfold twos
  have h0 : 0 ≤ v % (2 ^ 256 : Int) := Int.emod_nonneg _ (by norm_num)
  have h1 : v % (2 ^ 256 : Int) < 2 ^ 256 := Int.emod_lt_of_pos _ (by norm_num)
  omega

theorem twos_inj {a b : Int} (ha₁ : -(2 ^ 255 : Int) ≤ a) (ha₂ : a < 2 ^ 255)
    (hb₁ : -(2 ^ 255 : Int) ≤ b) (hb₂ : b < 2 ^ 255) (h : twos a = twos b) : a = b := by
  unfold twos at h
  have h0a : 0 ≤ a % (2 ^ 256 : Int) := Int.emod_nonneg _ (by norm_num)
  have h0b : 0 ≤ b % (2 ^ 256 : Int) := Int.emod_nonneg _ (by norm_num)
  have he : a % (2 ^ 256 : Int) = b % (2 ^ 256 : Int) := by omega
  have hd : (2 ^ 256 : Int) ∣ a - b := Int.ModEq.dvd he.symm
  obtain ⟨k, hk⟩ := hd
  have : k = 0 := by
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (2 ^ 256 : Int) * k ≤ -(2 ^ 256) := by nlinarith
      omega
    · exact hk0
    · have : (2 ^ 256 : Int) ≤ (2 ^ 256 : Int) * k := by nlinarith
      omega
  subst this
  omega

theorem int_range {n : Nat} {v : Int} (hn : n ≤ 256) (h₁ : -(2 ^ (n - 1) : Int) ≤ v)
    (h₂ : v < 2 ^ (n - 1)) : -(2 ^ 255 : Int) ≤ v ∧ v < 2 ^ 255 := by
  have : (2 ^ (n - 1) : Int) ≤ 2 ^ 255 := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor <;> omega

/-! ## Injectivity -/

theorem pow_lt_256 {n v : Nat} (hn : n ≤ 256) (hv : v < 2 ^ n) : v < 2 ^ 256 :=
  Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hn)

theorem typeHash_lt (defs : Types) (n : String) : typeHash defs n < 2 ^ 256 := keccak_lt _

/-- Equal `typeHash`es: equal `encodeType`, or a collision. -/
theorem typeHash_inj {defs₁ defs₂ : Types} {n₁ n₂ : String}
    (h : typeHash defs₁ n₁ = typeHash defs₂ n₂) :
    encodeType defs₁ n₁ = encodeType defs₂ n₂ ∨ Collision := by
  rcases keccak_inj h with h | h
  · exact .inl (utf8_inj h)
  · exact .inr h

mutual
theorem encodeValue_inj {defs₁ defs₂ : Types} (hw₁ : wellFormed defs₁ = true)
    (hw₂ : wellFormed defs₂ = true) : ∀ (t : Ty) (v₁ v₂ : Val), HasType defs₁ t v₁ →
    HasType defs₂ t v₂ → encodeValue defs₁ t v₁ = encodeValue defs₂ t v₂ → v₁ = v₂ ∨ Collision
  | t, .uint a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      rename_i n
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      exact .inl (by rw [word_inj (pow_lt_256 h₁.2.2.1 h₁.2.2.2) (pow_lt_256 h₂.2.2.1 h₂.2.2.2) h])
  | t, .int a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      rename_i n
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      obtain ⟨a₁, a₂⟩ := int_range h₁.2.2.1 h₁.2.2.2.1 h₁.2.2.2.2
      obtain ⟨b₁, b₂⟩ := int_range h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2
      exact .inl (by rw [twos_inj a₁ a₂ b₁ b₂ (word_inj (twos_lt a) (twos_lt b) h)])
  | t, .bool a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      have := word_inj (by split <;> norm_num) (by split <;> norm_num) h
      exact .inl (by cases a <;> cases b <;> simp_all)
  | t, .address a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      exact .inl (by rw [word_inj (by omega) (by omega) h])
  | t, .fixedBytes a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      rename_i n
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      exact .inl (by rw [(List.append_inj h (by omega)).1])
  | t, .bytes a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      rcases keccak_inj (word_inj (keccak_lt _) (keccak_lt _) h) with h | h
      · exact .inl (by rw [h])
      · exact .inr h
  | t, .string a, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      cases v₂ <;> simp only [HasType] at h₂
      rename_i b
      simp only [encodeValue] at h
      rcases keccak_inj (word_inj (keccak_lt _) (keccak_lt _) h) with h | h
      · exact .inl (by rw [utf8_inj h])
      · exact .inr h
  | t, .array as, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      rename_i t l
      cases v₂ <;> simp only [HasType] at h₂
      rename_i bs
      simp only [encodeValue] at h
      rcases keccak_inj (word_inj (keccak_lt _) (keccak_lt _) h) with h | h
      · rcases encodeElems_inj hw₁ hw₂ t as bs h₁.2 h₂.2 h with h | h
        · exact .inl (by rw [h])
        · exact .inr h
      · exact .inr h
  | t, .struct fs₁, v₂, h₁, h₂, h => by
      cases t <;> simp only [HasType] at h₁
      rename_i n
      cases v₂ <;> simp only [HasType] at h₂
      rename_i fs₂
      simp only [encodeValue] at h
      rcases keccak_inj (word_inj (keccak_lt _) (keccak_lt _) h) with h | h
      · obtain ⟨ht, hf⟩ := word_append_inj (typeHash_lt _ _) (typeHash_lt _ _) h
        rcases typeHash_inj ht with he | he
        · have hm := (encodeType_head_inj hw₁ hw₂ h₁.1 h₂.1 he).2
          rw [hm] at h₁ hf
          rcases encodeFields_inj hw₁ hw₂ (defs₂.members n) fs₁ fs₂ h₁.2 h₂.2 hf with h | h
          · exact .inl (by rw [h])
          · exact .inr h
        · exact .inr he
      · exact .inr h

theorem encodeElems_inj {defs₁ defs₂ : Types} (hw₁ : wellFormed defs₁ = true)
    (hw₂ : wellFormed defs₂ = true) : ∀ (t : Ty) (as bs : List Val), ElemsHave defs₁ t as →
    ElemsHave defs₂ t bs → encodeElems defs₁ t as = encodeElems defs₂ t bs → as = bs ∨ Collision
  | _, [], [], _, _, _ => .inl rfl
  | t, [], b :: bs, _, h₂, h => by
      simp only [ElemsHave] at h₂
      have := congrArg List.length h
      simp [encodeElems, encodeValue_length h₂.1] at this; omega
  | t, a :: as, [], h₁, _, h => by
      simp only [ElemsHave] at h₁
      have := congrArg List.length h
      simp [encodeElems, encodeValue_length h₁.1] at this
  | t, a :: as, b :: bs, h₁, h₂, h => by
      simp only [ElemsHave] at h₁ h₂
      simp only [encodeElems] at h
      obtain ⟨ha, hs⟩ := List.append_inj h (by rw [encodeValue_length h₁.1, encodeValue_length h₂.1])
      rcases encodeValue_inj hw₁ hw₂ t a b h₁.1 h₂.1 ha with ha | ha
      · rcases encodeElems_inj hw₁ hw₂ t as bs h₁.2 h₂.2 hs with hs | hs
        · exact .inl (by rw [ha, hs])
        · exact .inr hs
      · exact .inr ha

theorem encodeFields_inj {defs₁ defs₂ : Types} (hw₁ : wellFormed defs₁ = true)
    (hw₂ : wellFormed defs₂ = true) : ∀ (ms : List Member) (as bs : List Val),
    FieldsHave defs₁ ms as → FieldsHave defs₂ ms bs →
    encodeFields defs₁ ms as = encodeFields defs₂ ms bs → as = bs ∨ Collision
  | [], [], [], _, _, _ => .inl rfl
  | m :: ms, a :: as, b :: bs, h₁, h₂, h => by
      simp only [FieldsHave] at h₁ h₂
      simp only [encodeFields] at h
      obtain ⟨ha, hs⟩ := List.append_inj h (by rw [encodeValue_length h₁.1, encodeValue_length h₂.1])
      rcases encodeValue_inj hw₁ hw₂ m.type a b h₁.1 h₂.1 ha with ha | ha
      · rcases encodeFields_inj hw₁ hw₂ ms as bs h₁.2 h₂.2 hs with hs | hs
        · exact .inl (by rw [ha, hs])
        · exact .inr hs
      · exact .inr ha
  | [], _ :: _, _, h₁, _, _ | [], _, _ :: _, _, h₂, _ | _ :: _, [], _, h₁, _, _
  | _ :: _, _, [], _, h₂, _ => by simp_all [FieldsHave]
end

/-- Equal `hashStruct`s: same struct name, same `encodeType`, same field values, or a
collision. -/
theorem hashStruct_inj {defs₁ defs₂ : Types} {n₁ n₂ : String} {fs₁ fs₂ : List Val}
    (hw₁ : wellFormed defs₁ = true) (hw₂ : wellFormed defs₂ = true)
    (hn₁ : structName n₁ = true) (hn₂ : structName n₂ = true)
    (h₁ : FieldsHave defs₁ (defs₁.members n₁) fs₁) (h₂ : FieldsHave defs₂ (defs₂.members n₂) fs₂)
    (h : hashStruct defs₁ n₁ fs₁ = hashStruct defs₂ n₂ fs₂) :
    (n₁ = n₂ ∧ encodeType defs₁ n₁ = encodeType defs₂ n₂ ∧ defs₁.members n₁ = defs₂.members n₂ ∧
      fs₁ = fs₂) ∨ Collision := by
  unfold hashStruct encodeData at h
  rcases keccak_inj h with h | h
  · obtain ⟨ht, hf⟩ := word_append_inj (typeHash_lt _ _) (typeHash_lt _ _) h
    rcases typeHash_inj ht with he | he
    · obtain ⟨hn, hm⟩ := encodeType_head_inj hw₁ hw₂ hn₁ hn₂ he
      rw [hm] at h₁ hf
      rcases encodeFields_inj hw₁ hw₂ _ fs₁ fs₂ h₁ h₂ hf with hfs | hfs
      · exact .inl ⟨hn, he, hm, hfs⟩
      · exact .inr hfs
    · exact .inr he
  · exact .inr h

/-! ## Messages -/

/-- A message is well-typed: well-formed definitions, a valid primary name, one value of the
right type per member. -/
structure Message.WellTyped (m : Message) : Prop where
  defs : wellFormed m.defs = true
  primary : structName m.primary = true
  fields : FieldsHave m.defs (m.defs.members m.primary) m.fields

/-- Two messages are the same typed message: the same primary type, written the same way by
`encodeType` (so every struct type involved has the same definition), and the same values. -/
def Message.Same (m₁ m₂ : Message) : Prop :=
  m₁.primary = m₂.primary ∧ encodeType m₁.defs m₁.primary = encodeType m₂.defs m₂.primary ∧
    m₁.fields = m₂.fields

theorem Message.hash_inj {m₁ m₂ : Message} (h₁ : m₁.WellTyped) (h₂ : m₂.WellTyped)
    (h : m₁.hash = m₂.hash) : m₁.Same m₂ ∨ Collision := by
  rcases hashStruct_inj h₁.defs h₂.defs h₁.primary h₂.primary h₁.fields h₂.fields h with
    ⟨hn, he, _, hf⟩ | h
  · exact .inl ⟨hn, he, hf⟩
  · exact .inr h

/-! ## Domains -/

/-- A domain is well-typed: `chainId` and `verifyingContract` in range, a 32-byte salt. -/
structure Domain.WellTyped (d : Domain) : Prop where
  chainId : ∀ c, d.chainId = some c → c < 2 ^ 256
  verifyingContract : ∀ a, d.verifyingContract = some a → a < 2 ^ 160
  salt : ∀ s, d.salt = some s → s.length = 32

/-- The domain, read back from its fields. -/
def Domain.ofFields (fs : List (Member × Val)) : Domain where
  name := fs.findSome? fun | (⟨_, "name"⟩, .string s) => some s | _ => none
  version := fs.findSome? fun | (⟨_, "version"⟩, .string s) => some s | _ => none
  chainId := fs.findSome? fun | (⟨_, "chainId"⟩, .uint c) => some c | _ => none
  verifyingContract := fs.findSome? fun | (⟨_, "verifyingContract"⟩, .address a) => some a | _ => none
  salt := fs.findSome? fun | (⟨_, "salt"⟩, .fixedBytes s) => some s | _ => none

theorem Domain.ofFields_fields (d : Domain) : Domain.ofFields d.fields = d := by
  rcases d with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> simp [Domain.fields, Domain.ofFields]

theorem Domain.members (d : Domain) : d.defs.members "EIP712Domain" = d.fields.map (·.1) := by
  simp [Domain.defs, Types.members]

theorem Domain.wellFormed (d : Domain) : wellFormed d.defs = true := by
  rcases d with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;>
    simp [Domain.defs, Domain.fields] <;> decide

theorem Domain.fieldsHave {d : Domain} (hd : d.WellTyped) :
    FieldsHave d.defs (d.defs.members "EIP712Domain") (d.fields.map (·.2)) := by
  rw [Domain.members]
  obtain ⟨hc, hv, hs⟩ := hd
  rcases d with ⟨_ | _, _ | _, _ | c, _ | a, _ | s⟩ <;>
    simp_all [Domain.fields, FieldsHave, HasType]

theorem Domain.fields_inj {d₁ d₂ : Domain}
    (hm : d₁.fields.map (·.1) = d₂.fields.map (·.1)) (hv : d₁.fields.map (·.2) = d₂.fields.map (·.2)) :
    d₁ = d₂ := by
  have : d₁.fields = d₂.fields := by
    rw [← List.zip_unzip d₁.fields, ← List.zip_unzip d₂.fields]
    simp only [List.unzip_fst, List.unzip_snd, hm, hv]
  rw [← Domain.ofFields_fields d₁, ← Domain.ofFields_fields d₂, this]

theorem domainSeparator_inj {d₁ d₂ : Domain} (h₁ : d₁.WellTyped) (h₂ : d₂.WellTyped)
    (h : domainSeparator d₁ = domainSeparator d₂) : d₁ = d₂ ∨ Collision := by
  rcases hashStruct_inj (Domain.wellFormed d₁) (Domain.wellFormed d₂) (by decide) (by decide)
    (Domain.fieldsHave h₁) (Domain.fieldsHave h₂) h with ⟨_, _, hm, hv⟩ | h
  · rw [Domain.members, Domain.members] at hm
    exact .inl (Domain.fields_inj hm hv)
  · exact .inr h

/-! ## The digest -/

theorem digest_inj {d₁ d₂ : Domain} {m₁ m₂ : Message} (hd₁ : d₁.WellTyped) (hd₂ : d₂.WellTyped)
    (hm₁ : m₁.WellTyped) (hm₂ : m₂.WellTyped) (h : digest d₁ m₁ = digest d₂ m₂) :
    (d₁ = d₂ ∧ m₁.Same m₂) ∨ Collision := by
  unfold digest at h
  rcases keccak_inj h with h | h
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨hd, hm⟩ := word_append_inj (keccak_lt _) (keccak_lt _) h
    rcases domainSeparator_inj hd₁ hd₂ hd with hd | hd
    · rcases Message.hash_inj hm₁ hm₂ (word_inj (keccak_lt _) (keccak_lt _) hm) with hm | hm
      · exact .inl ⟨hd, hm⟩
      · exact .inr hm
    · exact .inr hd
  · exact .inr h

/-- Domain separation: a signature over one domain is not valid for another (a different chain
id, verifying contract, name, version or salt), unless keccak256 has a collision. -/
theorem digest_ne_of_domain_ne {d₁ d₂ : Domain} {m₁ m₂ : Message} (hd₁ : d₁.WellTyped)
    (hd₂ : d₂.WellTyped) (hm₁ : m₁.WellTyped) (hm₂ : m₂.WellTyped) (hne : d₁ ≠ d₂) :
    digest d₁ m₁ ≠ digest d₂ m₂ ∨ Collision := by
  by_cases h : digest d₁ m₁ = digest d₂ m₂
  · rcases digest_inj hd₁ hd₂ hm₁ hm₂ h with ⟨hd, _⟩ | hc
    · exact absurd hd hne
    · exact .inr hc
  · exact .inl h

end Eip712
