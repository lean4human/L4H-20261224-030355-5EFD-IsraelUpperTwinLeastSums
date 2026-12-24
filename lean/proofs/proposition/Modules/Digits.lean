import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Packed
import Convolve
namespace Twin

def indicator (i : ℕ) : ℕ := if TwinAt i then 1 else 0

theorem bits (x i : ℕ) : digit x i = (x >>> (18*i)) % 2^18 := by
  rw [digit,base,Nat.shiftRight_eq_div_pow,pow_mul]

theorem digitPacked {i : ℕ} (h : i < size) : digit packed i = indicator i := by
  rw [bits]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,indicator]
  by_cases e : j = 0
  · subst j
    simp only [Nat.add_zero,decide_eq_true (by decide : 0 < 18),Bool.true_and]
    split
    · rename_i t
      rw [(atIndex h).mpr t]
      rfl
    rename_i t
    rw [Bool.eq_false_iff.mpr (mt (atIndex h).mp t)]
    rfl
  have u : ∀ n : ℕ, n ≤ 1 → n.testBit j = false :=
    fun _ l => Nat.testBit_lt_two_pow (lt_of_le_of_lt l (Nat.one_lt_two_pow e))
  rw [u _ (by split <;> decide)]
  by_cases a : j < 18
  · have b : packed.testBit (18*i+j) = false := by
      apply Bool.eq_false_iff.mpr
      intro c
      have v := (support c).1
      omega
    simp [b]
  simp [a]

theorem coeffBound {k : ℕ} (l : k < size) : coeff packed k < base := by
  unfold coeff
  have t : (∑ i ∈ Finset.range (k+1), digit packed i * digit packed (k-i)) ≤
      ∑ _i ∈ Finset.range (k+1), (1 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    rw [digitPacked (by omega : i < size),digitPacked (by omega : k-i < size)]
    unfold indicator
    split <;> split <;> decide
  simp at t
  have : size < base := by decide
  omega

theorem small {k : ℕ} (l : k ≤ size) : tri packed k < base^k := by
  induction k with
  | zero => simp [tri]
  | succ k ih =>
    rw [triangleStep,pow_succ]
    have u := coeffBound (show k < size by omega)
    have a := Nat.mul_le_mul_left (base^k) u
    rw [Nat.mul_succ] at a
    have := ih (by omega)
    omega

theorem convolution {k : ℕ} (l : k < size) :
    digit (packed*packed) k = coeff packed k := by
  rw [digit,← Nat.mod_mul_right_div_self,← pow_succ,← reduce,
    Nat.mod_eq_of_lt (small l),triangleStep,Nat.add_mul_div_left _ _ (by
      exact Nat.pow_pos (by decide : 0 < base)),Nat.div_eq_of_lt (small l.le),zero_add]
end Twin
