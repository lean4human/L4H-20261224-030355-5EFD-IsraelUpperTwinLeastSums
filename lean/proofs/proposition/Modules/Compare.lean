import Trial
import Convolve
namespace Twin
open Delta

theorem digitMul {m n i : ℕ} (h : i < m) (b : n < base) :
    digit (stripes 18 m * n) i = n := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [successor _ _ (by decide),add_mul,one_mul,mul_assoc]
    change digit (base * (stripes 18 m * n) + n) i = n
    have pos : 0 < base := by decide
    cases i with
    | zero =>
      rw [digit,pow_zero,Nat.div_one,Nat.mul_add_mod,Nat.mod_eq_of_lt b]
    | succ i =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,add_comm,Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt b,zero_add]
      exact ih (by omega)

theorem smearBit {x k i : ℕ} (h : (smear x k).testBit i = true) :
    ∃ j, j < k ∧ x.testBit (j+i) = true := by
  induction k with
  | zero => simp [smear] at h
  | succ k ih =>
    rw [smear,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at h
    rcases h with a|a
    · exact ⟨k,by omega,a⟩
    obtain ⟨j,l,e⟩ := ih a
    exact ⟨j,by omega,e⟩

theorem halfBits (x i : ℕ) :
    digit x i / 2 = (x >>> (18*i+1)) % 131072 := by
  rw [digit,base,← pow_mul,Nat.shiftRight_eq_div_pow,pow_succ 2 (18*i),← Nat.div_div_eq_div_mul,
    show (2:ℕ)^18 = 2*131072 by decide,Nat.mod_mul_right_div_self]

theorem shiftHalves (x i : ℕ) :
    digit x i / 2 = (x >>> 1 >>> (18*i)) % 2^17 := by
  rw [halfBits,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,← pow_add,add_comm 1]
  rfl

theorem smaller {x n m i : ℕ} (h : trials x n m = true) (l : i < m)
    (b : n < base) : digit x i / 2 ≠ n := by
  have a := (of_decide_eq_true h).2
  have r := (stripeBit (by decide : 0 < 18)
    (by omega : 18*i < 18*m)).mpr (dvd_mul_right _ _)
  have e := congrArg (fun z : ℕ => z.testBit (18*i)) a
  simp only [Nat.testBit_and,r,Bool.and_true] at e
  obtain ⟨j,u,v⟩ := smearBit e
  rw [Nat.testBit_xor] at v
  intro g
  have w := digitMul l b
  rw [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow] at w
  rw [shiftHalves] at g
  have t := congrArg (fun z : ℕ => z.testBit j) (g.trans w.symm)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true u,
    decide_eq_true (by omega : j < 18),Bool.true_and] at t
  rw [add_comm j, Nat.testBit_shiftRight,t] at v
  simp at v
end Twin
