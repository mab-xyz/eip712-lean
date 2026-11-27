import Eip712.Lemmas

/-!
# Well-formed names, and parsing the head of `encodeType`

The EIP asks for "valid identifier" names. `isIdent` is the Solidity identifier syntax, and a
struct may not take the name of an atomic or dynamic type (`structName`). Under these rules
`encodeType` can be parsed back: its first `Name(type name,…)` gives the struct's name and
members (`encodeType_head_inj`). Nothing here is about the sorting of the dependencies.
-/

namespace Eip712

/-- `[A-Za-z0-9_$]`. -/
def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

/-- A Solidity identifier: nonempty, `[A-Za-z0-9_$]*`, not starting with a digit. -/
def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => !c.isDigit && identChar c && cs.all identChar

/-- A nonempty string of decimal digits. -/
def isDigits (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- The names of atomic and dynamic types, and any `uint…`, `int…`, `bytes…` with a decimal
suffix. -/
def isTypeName (s : String) : Bool :=
  s == "bool" || s == "address" || s == "bytes" || s == "string" ||
  (match s.toList with
   | 'u' :: 'i' :: 'n' :: 't' :: r => isDigits r
   | 'i' :: 'n' :: 't' :: r => isDigits r
   | 'b' :: 'y' :: 't' :: 'e' :: 's' :: r => isDigits r
   | _ => false)

/-- A valid struct name: an identifier that is not a type name. -/
def structName (s : String) : Bool := isIdent s && !isTypeName s

/-- A valid member type: every struct it refers to has a valid name. -/
def Ty.valid : Ty → Bool
  | .struct s => structName s
  | .array t _ => t.valid
  | _ => true

def Member.valid (m : Member) : Bool := m.type.valid && isIdent m.name

/-- Every member of every struct type in scope is valid. -/
def wellFormed (defs : Types) : Bool := defs.all fun d => d.members.all Member.valid

theorem members_valid {defs : Types} (h : wellFormed defs = true) (n : String) :
    ∀ m ∈ defs.members n, m.valid = true := by
  unfold Types.members
  split
  · rename_i d hd
    have hmem := List.mem_of_find?_eq_some hd
    simp only [wellFormed, List.all_eq_true] at h
    exact h d hmem
  · simp

/-! ## Characters -/

theorem isIdent_chars {s : String} (h : isIdent s = true) : ∀ c ∈ s.toList, identChar c = true := by
  unfold isIdent at h
  split at h
  · simp at h
  · rename_i c cs hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rw [hs]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.2
    · exact h.2 x hx

theorem isIdent_ne_nil {s : String} (h : isIdent s = true) : s.toList ≠ [] := by
  unfold isIdent at h
  split at h
  · simp at h
  · simp_all

theorem isDigits_toDigits (n : Nat) : isDigits (Nat.toDigits 10 n) = true := by
  simp only [isDigits, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  exact ⟨Nat.toDigits_ne_nil, fun c hc => Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc⟩

theorem identChar_of_digit {c : Char} (h : c.isDigit = true) : identChar c = true := by
  simp [identChar, Char.isAlphanum, h]

/-- Characters of a valid type name: identifier characters and brackets. -/
def nameChar (c : Char) : Bool := identChar c || c == '[' || c == ']'

@[simp] theorem toList_uint (n : Nat) :
    (Ty.uint n).name.toList = 'u' :: 'i' :: 'n' :: 't' :: Nat.toDigits 10 n := by
  simp [Ty.name, Nat.toString_eq_repr, Nat.toList_repr]

@[simp] theorem toList_int (n : Nat) :
    (Ty.int n).name.toList = 'i' :: 'n' :: 't' :: Nat.toDigits 10 n := by
  simp [Ty.name, Nat.toString_eq_repr, Nat.toList_repr]

@[simp] theorem toList_fixedBytes (n : Nat) :
    (Ty.fixedBytes n).name.toList = 'b' :: 'y' :: 't' :: 'e' :: 's' :: Nat.toDigits 10 n := by
  simp [Ty.name, Nat.toString_eq_repr, Nat.toList_repr]

@[simp] theorem toList_bool : Ty.bool.name.toList = ['b', 'o', 'o', 'l'] := by simp [Ty.name]
@[simp] theorem toList_address :
    Ty.address.name.toList = ['a', 'd', 'd', 'r', 'e', 's', 's'] := by simp [Ty.name]
@[simp] theorem toList_bytes : Ty.bytes.name.toList = ['b', 'y', 't', 'e', 's'] := by simp [Ty.name]
@[simp] theorem toList_string :
    Ty.string.name.toList = ['s', 't', 'r', 'i', 'n', 'g'] := by simp [Ty.name]
@[simp] theorem toList_struct (s : String) : (Ty.struct s).name.toList = s.toList := by simp [Ty.name]

/-- The digits of an array suffix: none for `T[]`, the length for `T[n]`. -/
def lenDigits : Option Nat → List Char
  | none => []
  | some n => Nat.toDigits 10 n

@[simp] theorem toList_array (t : Ty) (l : Option Nat) :
    (Ty.array t l).name.toList = t.name.toList ++ '[' :: (lenDigits l ++ [']']) := by
  cases l <;> simp [Ty.name, lenDigits, Nat.toString_eq_repr, Nat.toList_repr]

theorem lenDigits_digit {l : Option Nat} : ∀ c ∈ lenDigits l, c.isDigit = true := by
  cases l with
  | none => simp [lenDigits]
  | some n => exact fun c hc => Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc

/-- A non-array valid type name has identifier characters only. -/
theorem name_identChars : ∀ {t : Ty}, t.valid = true → (∀ e l, t ≠ .array e l) →
    ∀ c ∈ t.name.toList, identChar c = true
  | .uint n, _, _, c, hc => by
      simp only [toList_uint, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | hc <;> first | rfl |
        exact identChar_of_digit (Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc)
  | .int n, _, _, c, hc => by
      simp only [toList_int, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc <;> first | rfl |
        exact identChar_of_digit (Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc)
  | .fixedBytes n, _, _, c, hc => by
      simp only [toList_fixedBytes, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | hc <;> first | rfl |
        exact identChar_of_digit (Nat.isDigit_of_mem_toDigits (by omega) (by omega) hc)
  | .bool, _, _, c, hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl <;> rfl
  | .address, _, _, c, hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | .bytes, _, _, c, hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
  | .string, _, _, c, hc => by simp at hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | .struct s, hv, _, c, hc => by
      simp only [Ty.valid, structName, Bool.and_eq_true] at hv
      exact isIdent_chars hv.1 c (by simpa using hc)
  | .array e l, _, h, _, _ => absurd rfl (h e l)

theorem name_nameChars : ∀ {t : Ty}, t.valid = true → ∀ c ∈ t.name.toList, nameChar c = true
  | .array e l, hv, c, hc => by
      simp only [toList_array, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | rfl | hc | rfl
      · exact name_nameChars (t := e) hv c hc
      · rfl
      · simp [nameChar, identChar_of_digit (lenDigits_digit c hc)]
      · rfl
  | .uint _, hv, c, hc | .int _, hv, c, hc | .fixedBytes _, hv, c, hc | .bool, hv, c, hc
  | .address, hv, c, hc | .bytes, hv, c, hc | .string, hv, c, hc | .struct _, hv, c, hc => by
      simp [nameChar, name_identChars hv (by intros; simp) c hc]

/-! ## Type names are injective -/

theorem typeName_of_list {s : String} (h : isTypeName s = true) (hv : structName s = true) : False := by
  simp [structName, h] at hv

theorem isTypeName_name {t : Ty} (hs : ∀ s, t ≠ .struct s) (ha : ∀ e l, t ≠ .array e l) :
    isTypeName (String.ofList t.name.toList) = true := by
  cases t with
  | «struct» s => exact absurd rfl (hs s)
  | array e l => exact absurd rfl (ha e l)
  | uint n => simp [isTypeName, isDigits_toDigits]
  | int n => simp [isTypeName, isDigits_toDigits]
  | fixedBytes n => simp [isTypeName, isDigits_toDigits]
  | bool => simp [isTypeName, Ty.name]
  | address => simp [isTypeName, Ty.name]
  | bytes => simp [isTypeName, Ty.name]
  | string => simp [isTypeName, Ty.name]

/-- A valid struct name is not the name of a non-struct, non-array type. -/
theorem structName_ne {s : String} (hv : structName s = true) {t : Ty} (hs : ∀ s, t ≠ .struct s)
    (ha : ∀ e l, t ≠ .array e l) (h : s.toList = t.name.toList) : False := by
  have := isTypeName_name hs ha
  rw [← h, String.ofList_toList] at this
  exact typeName_of_list this hv

theorem not_rbracket_of_ident {l : List Char} (h : ∀ c ∈ l, identChar c = true) : ']' ∉ l :=
  fun hm => absurd (h _ hm) (by decide)

theorem Ty.name_inj {t₁ t₂ : Ty} (hv₁ : t₁.valid = true) (hv₂ : t₂.valid = true)
    (h : t₁.name.toList = t₂.name.toList) : t₁ = t₂ := by
  induction t₁ generalizing t₂
  case array e₁ l₁ ih =>
    cases t₂
    case array e₂ l₂ =>
      simp only [toList_array] at h
      have h' := congrArg List.reverse h
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h'
      have nb : ∀ {l : Option Nat}, '[' ∉ (lenDigits l).reverse := fun hm =>
        absurd (lenDigits_digit _ (List.mem_reverse.mp hm)) (by decide)
      obtain ⟨hd, hn⟩ := split_at nb nb h'
      have hd' : lenDigits l₁ = lenDigits l₂ := List.reverse_inj.mp hd
      have he : e₁ = e₂ := ih hv₁ hv₂ (List.reverse_inj.mp hn)
      have hl : l₁ = l₂ := by
        cases l₁ <;> cases l₂ <;> simp only [lenDigits] at hd'
        · rfl
        · exact absurd hd'.symm Nat.toDigits_ne_nil
        · exact absurd hd' Nat.toDigits_ne_nil
        · rw [toDigits_inj hd']
      rw [he, hl]
    all_goals
      exfalso
      have hm : ']' ∈ (Ty.array e₁ l₁).name.toList := by simp
      rw [h] at hm
      exact not_rbracket_of_ident (name_identChars hv₂ (by intros; simp)) hm
  case «struct» s =>
    cases t₂
    case «struct» s₂ =>
      simp only [toList_struct] at h
      rw [String.toList_injective h]
    case array e l =>
      exfalso
      have hm : ']' ∈ (Ty.array e l).name.toList := by simp
      rw [← h] at hm
      exact not_rbracket_of_ident (name_identChars hv₁ (by intros; simp)) hm
    all_goals
      exfalso
      simp only [Ty.valid] at hv₁
      exact structName_ne hv₁ (t := _) (h := (toList_struct s).symm.trans h)
        (by intros; simp) (by intros; simp)
  all_goals
    cases t₂
    case «struct» s =>
      exfalso
      simp only [Ty.valid] at hv₂
      exact structName_ne hv₂ (t := _) (h := (h.trans (toList_struct s)).symm)
        (by intros; simp) (by intros; simp)
    case array e l =>
      exfalso
      have hm : ']' ∈ (Ty.array e l).name.toList := by simp
      rw [← h] at hm
      exact not_rbracket_of_ident (name_identChars hv₁ (by intros; simp)) hm
    all_goals first
      | rfl
      | (simp at h; done)
      | (simp at h; rw [toDigits_inj h])

/-! ## Parsing the head of `encodeType` -/

/-- `type ‖ " " ‖ name`. -/
def memberStr (m : Member) : String := m.type.name ++ " " ++ m.name

theorem memberStr_toList (m : Member) :
    (memberStr m).toList = m.type.name.toList ++ ' ' :: m.name.toList := by
  simp [memberStr]

theorem not_mem_of_nameChars {c : Char} (hc : nameChar c = false) {l : List Char}
    (h : ∀ x ∈ l, nameChar x = true) : c ∉ l :=
  fun hm => by rw [h c hm] at hc; exact Bool.noConfusion hc

theorem not_mem_of_identChars {c : Char} (hc : identChar c = false) {l : List Char}
    (h : ∀ x ∈ l, identChar x = true) : c ∉ l :=
  fun hm => by rw [h c hm] at hc; exact Bool.noConfusion hc

theorem memberStr_inj {m₁ m₂ : Member} (h₁ : m₁.valid = true) (h₂ : m₂.valid = true)
    (h : (memberStr m₁).toList = (memberStr m₂).toList) : m₁ = m₂ := by
  simp only [Member.valid, Bool.and_eq_true] at h₁ h₂
  rw [memberStr_toList, memberStr_toList] at h
  obtain ⟨ht, hn⟩ := split_at (not_mem_of_nameChars (by decide) (name_nameChars h₁.1))
    (not_mem_of_nameChars (by decide) (name_nameChars h₂.1)) h
  have := Ty.name_inj h₁.1 h₂.1 ht
  cases m₁; cases m₂
  simp only at this hn ⊢
  rw [this, String.toList_injective hn]

/-- The characters of a member string: name characters and one space. -/
theorem memberStr_chars {m : Member} (h : m.valid = true) :
    ∀ c ∈ (memberStr m).toList, nameChar c = true ∨ c = ' ' := by
  simp only [Member.valid, Bool.and_eq_true] at h
  intro c hc
  rw [memberStr_toList] at hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc
  · exact .inl (name_nameChars h.1 c hc)
  · exact .inr rfl
  · exact .inl (by simp [nameChar, isIdent_chars h.2 c hc])

theorem intercalate_cons_ne_nil {c : Char} {x : List Char} {xs : List (List Char)} (hx : x ≠ []) :
    [c].intercalate (x :: xs) ≠ [] := by
  cases xs <;> simp [List.intercalate_cons_cons, hx]

/-- `[c].intercalate` is injective on nonempty lists without `c`. -/
theorem intercalate_inj {c : Char} : ∀ {L₁ L₂ : List (List Char)},
    (∀ x ∈ L₁, x ≠ [] ∧ c ∉ x) → (∀ x ∈ L₂, x ≠ [] ∧ c ∉ x) →
    [c].intercalate L₁ = [c].intercalate L₂ → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], x :: xs, _, h₂, h =>
      absurd h.symm (intercalate_cons_ne_nil (h₂ x (by simp)).1)
  | x :: xs, [], h₁, _, h =>
      absurd h (intercalate_cons_ne_nil (h₁ x (by simp)).1)
  | x :: [], y :: [], _, _, h => by simp at h; rw [h]
  | x :: [], y :: z :: zs, h₁, _, h => by
      simp only [List.intercalate_singleton, List.intercalate_cons_cons, List.append_assoc,
        List.singleton_append] at h
      exact absurd (h ▸ List.mem_append_right _ List.mem_cons_self) (h₁ x (by simp)).2
  | x :: z :: zs, y :: [], h₁, h₂, h => by
      simp only [List.intercalate_singleton, List.intercalate_cons_cons, List.append_assoc,
        List.singleton_append] at h
      exact absurd (h ▸ List.mem_append_right _ List.mem_cons_self) (h₂ y (by simp)).2
  | x :: z :: zs, y :: w :: ws, h₁, h₂, h => by
      simp only [List.intercalate_cons_cons, List.append_assoc, List.singleton_append] at h
      obtain ⟨hxy, hr⟩ := split_at (h₁ x (by simp)).2 (h₂ y (by simp)).2 h
      have ht := intercalate_inj (L₁ := z :: zs) (L₂ := w :: ws)
        (fun a ha => h₁ a (List.mem_cons_of_mem _ ha)) (fun a ha => h₂ a (List.mem_cons_of_mem _ ha))
        (by simpa [List.intercalate] using hr)
      rw [hxy, ht]

theorem map_inj_of {α β} {f : α → β} {p : α → Prop} (hf : ∀ a b, p a → p b → f a = f b → a = b) :
    ∀ {l₁ l₂ : List α}, (∀ a ∈ l₁, p a) → (∀ a ∈ l₂, p a) → l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, b :: bs, h₁, h₂, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf a b (h₁ a (by simp)) (h₂ b (by simp)) h.1,
        map_inj_of hf (fun x hx => h₁ x (by simp [hx])) (fun x hx => h₂ x (by simp [hx])) h.2]

/-- The body of a struct encoding: its members, comma-separated. -/
theorem body_inj {ms₁ ms₂ : List Member} (h₁ : ∀ m ∈ ms₁, m.valid = true)
    (h₂ : ∀ m ∈ ms₂, m.valid = true)
    (h : [','].intercalate (ms₁.map fun m => (memberStr m).toList) =
      [','].intercalate (ms₂.map fun m => (memberStr m).toList)) : ms₁ = ms₂ := by
  have ok : ∀ {ms : List Member}, (∀ m ∈ ms, m.valid = true) →
      ∀ x ∈ ms.map (fun m => (memberStr m).toList), x ≠ [] ∧ ',' ∉ x := by
    intro ms hms x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    refine ⟨by simp [memberStr_toList], fun hc => ?_⟩
    rcases memberStr_chars (hms m hm) ',' hc with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  exact map_inj_of (fun a b ha hb => memberStr_inj ha hb) h₁ h₂ (intercalate_inj (ok h₁) (ok h₂) h)

theorem encodeStruct_toList (n : String) (ms : List Member) :
    (encodeStruct n ms).toList = n.toList ++ '(' ::
      ([','].intercalate (ms.map fun m => (memberStr m).toList) ++ [')']) := by
  simp [encodeStruct, memberStr, String.toList_intercalate, Function.comp_def]

theorem encodeType_toList (defs : Types) (n : String) : ∃ rest,
    (encodeType defs n).toList = (encodeStruct n (defs.members n)).toList ++ rest :=
  ⟨((dependencies defs n).map fun m => encodeStruct m (defs.members m)).flatMap String.toList,
    by simp [encodeType, String.toList_join]⟩

theorem mem_intercalate_sep {c x : Char} : ∀ {L : List (List Char)},
    x ∈ [c].intercalate L → x = c ∨ ∃ l ∈ L, x ∈ l
  | [], h => by simp at h
  | [a], h => .inr ⟨a, by simp, by simpa using h⟩
  | a :: b :: L, h => by
      simp only [List.intercalate_cons_cons, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact .inr ⟨a, by simp, h⟩
      · exact .inl h
      · rcases mem_intercalate_sep h with h | ⟨l, hl, hx⟩
        · exact .inl h
        · exact .inr ⟨l, List.mem_cons_of_mem _ hl, hx⟩

/-- No `)` in the body: member strings have name characters and spaces, plus the commas. -/
theorem rparen_not_mem_body {ms : List Member} (h : ∀ m ∈ ms, m.valid = true) :
    ')' ∉ [','].intercalate (ms.map fun m => (memberStr m).toList) := by
  intro hm
  rcases mem_intercalate_sep hm with h' | ⟨l, hl, hc⟩
  · exact absurd h' (by decide)
  · obtain ⟨m, hmm, rfl⟩ := List.mem_map.mp hl
    rcases memberStr_chars (h m hmm) ')' hc with h'' | h''
    · exact absurd h'' (by decide)
    · exact absurd h'' (by decide)

/-- Equal `encodeType` strings name the same struct, with the same members. -/
theorem encodeType_head_inj {defs₁ defs₂ : Types} {n₁ n₂ : String}
    (hw₁ : wellFormed defs₁ = true) (hw₂ : wellFormed defs₂ = true)
    (hn₁ : structName n₁ = true) (hn₂ : structName n₂ = true)
    (h : encodeType defs₁ n₁ = encodeType defs₂ n₂) :
    n₁ = n₂ ∧ defs₁.members n₁ = defs₂.members n₂ := by
  obtain ⟨r₁, e₁⟩ := encodeType_toList defs₁ n₁
  obtain ⟨r₂, e₂⟩ := encodeType_toList defs₂ n₂
  have h' := congrArg String.toList h
  rw [e₁, e₂, encodeStruct_toList, encodeStruct_toList] at h'
  simp only [List.append_assoc, List.cons_append] at h'
  have ni : ∀ {s : String}, structName s = true → '(' ∉ s.toList := fun hs =>
    not_mem_of_identChars (by decide)
      (isIdent_chars (by simp only [structName, Bool.and_eq_true] at hs; exact hs.1))
  obtain ⟨hn, hb⟩ := split_at (ni hn₁) (ni hn₂) h'
  obtain ⟨hb', _⟩ := split_at (rparen_not_mem_body (members_valid hw₁ n₁))
    (rparen_not_mem_body (members_valid hw₂ n₂)) hb
  exact ⟨String.toList_injective hn,
    body_inj (members_valid hw₁ n₁) (members_valid hw₂ n₂) hb'⟩

end Eip712
