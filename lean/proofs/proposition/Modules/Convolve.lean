import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq
open Finset
namespace Twin
def base : ℕ := 2^18
def digit (x i : ℕ) := x/base^i%base

theorem expand (x k : ℕ) :
    x % base^k = ∑ i ∈ range k, base^i * digit x i := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih => rw [pow_succ,Nat.mod_mul,ih,sum_range_succ,digit]

def tri (x k : ℕ) := ∑ i ∈ range k, base^i * digit x i * (x % base^(k-i))
def coeff (x k : ℕ) := ∑ i ∈ range (k+1), digit x i * digit x (k-i)

theorem sumEq {n : ℕ} (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) : (∑ i ∈ s, f i) % n = (∑ i ∈ s, g i) % n := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t b ih =>
    rw [sum_insert b,sum_insert b]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem reduce (x k : ℕ) : tri x k % base^k = x*x % base^k := by
  rw [← Nat.mod_mul_mod x x (base^k),expand x k,sum_mul,tri]
  apply sumEq
  intro i hi
  have a : i ≤ k := (mem_range.mp hi).le
  rw [show base^k = base^i * base^(k-i) by rw [← pow_add,Nat.add_sub_of_le a],
    mul_assoc,mul_assoc]
  exact (Nat.ModEq.mul_left (digit x i) (Nat.mod_modEq x (base^(k-i)))).mul_left' _

theorem triangleStep (x k : ℕ) : tri x (k+1) = tri x k + base^k * coeff x k := by
  unfold tri coeff
  rw [sum_range_succ,sum_range_succ (fun i => digit x i * digit x (k-i)),mul_add,
    ← add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have a := mem_range.mp hi
    rw [show k+1-i = k-i+1 by omega,pow_succ,Nat.mod_mul,mul_add,← mul_assoc,
      show base^i * digit x i * base^(k-i) = base^k * digit x i by
        rw [mul_right_comm,← pow_add, Nat.add_sub_of_le a.le],mul_assoc,mul_assoc (base^k)]
    rfl
  simp [digit,mul_assoc]
end Twin
