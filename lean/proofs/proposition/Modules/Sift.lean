import Mask
namespace Twin
open Delta
def size : ℕ := 160821

def mark (d : ℕ) := stripes (3*d) ((6*size)/d+1) ^^^ (2^(3*d))

def crossed : ℕ → ℕ
| 0 => 0
| k+1 => crossed k ||| mark (k+2)

theorem markBit {d i : ℕ} (l : i < 6*size) (a : 2 ≤ d) :
    (mark d).testBit (3*i) = true ↔ d ∣ i ∧ i ≠ d := by
  have h : i < d*((6*size)/d+1) := by
    rw [mul_comm]
    exact l.trans ((Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_self _))
  have e := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 3)
  rw [← mul_assoc] at e
  have u := stripeBit (by omega : 0 < 3*d) e
  rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)] at u
  rw [mark,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases t : i = d
  · subst i
    rw [u.mpr (dvd_refl d)]
    simp
  simp [t,show 3*d ≠ 3*i by omega,u]

theorem crossBit {k i : ℕ} (l : i < 6*size) :
    (crossed k).testBit (3*i) = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d ∣ i ∧ i ≠ d := by
  induction k with
  | zero =>
    simp only [crossed]
    simp
    omega
  | succ k ih =>
    rw [crossed,Nat.testBit_or,Bool.or_eq_true,ih,markBit l (by omega)]
    constructor
    · rintro (⟨d,a,b,c,e⟩|⟨c,e⟩)
      · exact ⟨d,a,by omega,c,e⟩
      exact ⟨k+2,by omega,le_rfl,c,e⟩
    rintro ⟨d,a,b,c,e⟩
    by_cases t : d = k+2
    · subst d; exact .inr ⟨c,e⟩
    exact .inl ⟨d,a,by omega,c,e⟩

theorem sift {i : ℕ} (a : 2 ≤ i) (l : i < 6*size) :
    (crossed 982).testBit (3*i) = false ↔ i.Prime := by
  rw [← Bool.not_eq_true,crossBit l]
  constructor
  · intro h
    by_contra e
    have g := Nat.minFac_sq_le_self (by omega : 0 < i) e
    have p := Nat.minFac_prime (by omega : i ≠ 1)
    have m : i.minFac ≤ 982+1 := by
      by_contra! f
      have w : 984^2 ≤ i.minFac^2 := Nat.pow_le_pow_left f 2
      unfold size at l
      omega
    exact h ⟨_,p.two_le,m,Nat.minFac_dvd i,fun t => e (t.symm ▸ p)⟩
  rintro p ⟨d,u,_,v,w⟩
  exact w (((Nat.dvd_prime p).mp v).resolve_left (by omega)).symm
end Twin
