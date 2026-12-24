import Sift
namespace Twin
open Delta
def TwinAt (j : ℕ) := (6*j+1).Prime ∧ (6*j-1).Prime
instance (j : ℕ) : Decidable (TwinAt j) := by unfold TwinAt; infer_instance

def marks := stripes 18 size ^^^ 1
def packed :=
  let c := crossed 982
  marks &&& (marks ^^^ ((c >>> 3) ||| (c <<< 3)))

theorem stripesBelow {p k : ℕ} (_h : 1 < 2^p) :
    stripes p k < 2^(p*k) := by
  unfold stripes
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (by have := Nat.pow_pos (n:=p*k) (by decide : 0 < 2); omega)

theorem atIndex {j : ℕ} (l : j < size) : packed.testBit (18*j) = true ↔ TwinAt j := by
  by_cases z : j = 0
  · subst j
    have w : marks.testBit 0 = false := by
      rw [marks,Nat.testBit_xor,(stripeBit (by decide : 0 < 18)
        (by unfold size; decide : 0 < 18*size)).mpr (dvd_zero _)]
      rfl
    rw [packed,Nat.testBit_and,show 18*0 = 0 by rfl,w]
    simp [TwinAt,Nat.not_prime_one]
  have w : marks.testBit (18*j) = true := by
    rw [marks,Nat.testBit_xor,(stripeBit (by decide : 0 < 18)
      (by omega : 18*j < 18*size)).mpr (dvd_mul_right _ _),
      show 1 = (2:ℕ)^0 by rfl,Nat.testBit_two_pow,decide_eq_false (by omega : 0 ≠ 18*j)]
    rfl
  simp only [packed,Nat.testBit_and,w,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,decide_eq_true (by omega : 18*j ≥ 3),Bool.true_and]
  rw [show 3+18*j = 3*(6*j+1) by omega,show 18*j-3 = 3*(6*j-1) by omega]
  unfold TwinAt
  rw [← sift (by omega : 2 ≤ 6*j+1) (by omega),← sift (by omega : 2 ≤ 6*j-1) (by omega)]
  simp

theorem support {i : ℕ} (h : packed.testBit i = true) : 18 ∣ i ∧ i < 18*size := by
  rw [packed,Nat.testBit_and,Bool.and_eq_true] at h
  have a := h.1
  rw [marks,Nat.testBit_xor,show 1 = (2:ℕ)^0 by rfl,Nat.testBit_two_pow] at a
  by_cases z : i = 0
  · subst i; exact ⟨dvd_zero _,by unfold size; decide⟩
  simp only [decide_eq_false (Ne.symm z),Bool.xor_false] at a
  have l : i < 18*size := by
    by_contra! u
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) u
    have e := lt_of_lt_of_le (stripesBelow (by decide : 1 < (2:ℕ)^18) (k:=size)) v
    have r := congrArg (fun n : ℕ => n.testBit i) (Nat.and_two_pow_sub_one_eq_mod (stripes 18 size) i)
    rw [Nat.mod_eq_of_lt e] at r
    simp [a] at r
  exact ⟨(stripeBit (by decide) l).mp a,l⟩
end Twin
