import Eip712.Basic

/-!
# Byte, word and string lemmas used by the injectivity proofs
-/

namespace Eip712

open Contracts.ProofKit

/-- Two different byte strings with the same Keccak-256. Every injectivity theorem holds unless
one exists. -/
def Collision : Prop := ∃ a b : List UInt8, a ≠ b ∧ keccak a = keccak b

theorem keccak_inj {a b : List UInt8} (h : keccak a = keccak b) : a = b ∨ Collision := by
  by_cases hab : a = b
  · exact .inl hab
  · exact .inr ⟨a, b, hab, h⟩

theorem keccak_lt (a : List UInt8) : keccak a < 2 ^ 256 := keccakBytes_lt a

theorem fromBE_append_single (l : List UInt8) (b : UInt8) :
    fromBE (l ++ [b]) = fromBE l * 256 + b.toNat := by
  simp [fromBE, List.foldl_append]

theorem fromBE_toBE (n x : Nat) : fromBE (toBE n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [toBE, fromBE, Nat.mod_one]
  | succ n ih =>
    rw [toBE, fromBE_append_single, ih]
    have hb : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by norm_num))
    rw [hb, pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    ring

@[simp] theorem word_length (x : Nat) : (word x).length = 32 := toBE_length 32 x

theorem word_inj {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : word x = word y) : x = y := by
  have := congrArg fromBE h
  rw [fromBE_toBE, fromBE_toBE, show (256 : Nat) ^ 32 = 2 ^ 256 by norm_num,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact this

/-- Equal word-prefixed byte strings: equal first words and equal rests. -/
theorem word_append_inj {x y : Nat} {a b : List UInt8} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (h : word x ++ a = word y ++ b) : x = y ∧ a = b := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨word_inj hx hy h1, h2⟩

theorem utf8_inj {s t : String} (h : utf8 s = utf8 t) : s = t := by
  unfold utf8 at h
  have h' : s.toUTF8.data = t.toUTF8.data := Array.toList_inj.mp h
  have h'' : s.toUTF8 = t.toUTF8 := by
    cases hs : s.toUTF8; cases ht : t.toUTF8; simp_all
  simpa [String.toByteArray_inj] using h''

/-! ## Decimal digits -/

theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10) (h : a.digitChar = b.digitChar) :
    a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (exact absurd h (by decide))

theorem toDigits_inj : ∀ {a b : Nat}, Nat.toDigits 10 a = Nat.toDigits 10 b → a = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b h
    rw [Nat.toDigits_eq_if (by omega), Nat.toDigits_eq_if (b := 10) (n := b) (by omega)] at h
    split at h <;> split at h
    · exact digitChar_inj ‹_› ‹_› (List.cons.inj h).1
    · exfalso
      have := congrArg List.length h
      simp at this
    · exfalso
      have := congrArg List.length h
      simp at this
    · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have hq : a / 10 = b / 10 := ih _ (Nat.div_lt_self (by omega) (by omega)) h1
      have hr : a % 10 = b % 10 :=
        digitChar_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (List.singleton_inj.mp h2)
      omega

theorem repr_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have := congrArg String.toList h
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at this
  exact toDigits_inj this

theorem isDigit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit := by
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by omega) (by omega) h

theorem repr_toList_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  simp [Nat.toString_eq_repr, Nat.toList_repr, Nat.toDigits_ne_nil]

/-! ## Splitting lists at a separator -/

/-- Two lists that split at the first `c`, which neither prefix contains, have equal prefixes
and equal rests. -/
theorem split_at {c : Char} : ∀ {a₁ a₂ r₁ r₂ : List Char}, c ∉ a₁ → c ∉ a₂ →
    a₁ ++ c :: r₁ = a₂ ++ c :: r₂ → a₁ = a₂ ∧ r₁ = r₂
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], x :: _, _, _, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h2
  | x :: _, [], _, _, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h1
  | x :: a₁, y :: a₂, r₁, r₂, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨e1, e2⟩ := split_at (fun hm => h1 (List.mem_cons_of_mem _ hm))
        (fun hm => h2 (List.mem_cons_of_mem _ hm)) h
      exact ⟨by rw [e1], e2⟩

end Eip712
