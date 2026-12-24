import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Factorial
namespace Delta
def stripes (p k : ℕ) := (2^(p*k)-1)/(2^p-1)

theorem geom (p k : ℕ) (_hp : 0 < p) :
    2^(p*k)-1 = stripes p k * (2^p-1) := by
  have h : 2^p-1 ∣ 2^(p*k)-1 := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2^p) 1 k
  exact (Nat.div_mul_cancel h).symm

theorem successor (p k : ℕ) (hp : 0 < p) :
    stripes p (k+1) = 2^p * stripes p k + 1 := by
  have h : 1 < 2^p := Nat.one_lt_two_pow (by omega : p ≠ 0)
  apply Nat.div_eq_of_eq_mul_left (by omega : 0 < 2^p-1)
  rw [mul_add,mul_one,pow_add,add_mul,one_mul,mul_assoc,← geom _ _ hp]
  have g : 0 < 2^(p*k) := by exact Nat.pow_pos (by decide)
  rw [Nat.mul_sub_left_distrib,mul_one,mul_comm (2^(p*k))]
  have := Nat.le_mul_of_pos_right (2^p) g
  omega

theorem stripeBit {p k i : ℕ} (hp : 0 < p) (hi : i < p*k) :
    (stripes p k).testBit i = true ↔ p ∣ i := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    rw [successor _ _ hp,Nat.testBit_two_pow_mul_add _
      (Nat.one_lt_two_pow (by omega : p ≠ 0))]
    split
    · rename_i h
      rw [show 1 = (2:ℕ)^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq]
      exact ⟨fun e => e ▸ dvd_zero p,fun d => by
        by_contra ne
        exact (not_le_of_gt h) (Nat.le_of_dvd (by omega) d)⟩
    · rw [Nat.mul_succ] at hi
      rw [ih (by omega),Nat.dvd_sub_iff_left (by omega) (dvd_refl p)]
end Delta
