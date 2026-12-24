import Digits
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace Twin
open Finset

def pair (k i : ℕ) := i < k-i ∧ TwinAt i ∧ TwinAt (k-i)
instance (k i : ℕ) : Decidable (pair k i) := by unfold pair; infer_instance
def part (k i : ℕ) := if pair k i then 1 else 0
def diagonal (k i : ℕ) := if i = k-i then indicator i else 0

theorem pieces {k i : ℕ} (l : k < size) (u : i ≤ k) :
    digit packed i * digit packed (k-i) =
      part k i + part k (k-i) + diagonal k i := by
  rw [digitPacked (u.trans_lt l),digitPacked (by omega : k-i < size)]
  have z : k-(k-i) = i := by omega
  rcases lt_trichotomy i (k-i) with a|a|a
  · by_cases x : TwinAt i <;> by_cases y : TwinAt (k-i) <;>
      simp [part,pair,diagonal,indicator,z,a,a.not_gt,a.ne,x,y]
  · by_cases x : TwinAt i <;> simp [part,pair,diagonal,indicator,← a,x]
  by_cases x : TwinAt i <;> by_cases y : TwinAt (k-i) <;>
    simp [part,pair,diagonal,indicator,z,a,a.not_gt,a.ne',x,y]

theorem smallDiagonal (k : ℕ) :
    ∑ i ∈ range (k+1), diagonal k i ≤ 1 := by
  rw [Finset.sum_eq_single_of_mem (k/2) (mem_range.mpr (by omega))]
  · unfold diagonal indicator
    split
    · split <;> decide
    decide
  intro i hi ne
  rw [mem_range] at hi
  simp [diagonal,show i ≠ k-i by omega]

def lefts (k : ℕ) := (range (k+1)).filter (fun i => pair k i)

theorem unordered {k : ℕ} (l : k < size) :
    digit (packed*packed) k / 2 = (lefts k).card := by
  rw [convolution l,coeff]
  have e : (∑ i ∈ range (k+1), digit packed i * digit packed (k-i)) =
      ∑ i ∈ range (k+1), (part k i + part k (k-i) + diagonal k i) :=
    sum_congr rfl fun i hi => pieces l (Nat.le_of_lt_succ (mem_range.mp hi))
  have r := sum_range_reflect (part k) (k+1)
  rw [Nat.add_sub_cancel] at r
  have u : ∑ i ∈ range (k+1), part k i = (lefts k).card := by
    simp [part,lefts]
  rw [e,sum_add_distrib,sum_add_distrib,r,u]
  have := smallDiagonal k
  omega
end Twin
