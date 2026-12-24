import Ways
import Compare
import Examples
import Combine
namespace Twin

theorem least (n : ℕ) (l : 1 ≤ n) (u : n ≤ 500) :
    ∃ z : ℤ, israelTable[n-1]? = some z ∧ israelLeast n z := by
  by_cases e : n = 1
  · subst n
    exact ⟨12,by decide,first⟩
  obtain ⟨j,t⟩ := all n (by omega) (by omega)
  simp only [test,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
  obtain ⟨⟨⟨a,b⟩,h⟩,v⟩ := t
  refine ⟨_,v,.inl ⟨6*j+2,by omega,rfl,?_,?_⟩⟩
  · rw [ways b,halfBits]
    exact (of_decide_eq_true h).1
  intro m _ lt equal
  obtain ⟨k,rfl⟩ := special (show 1 < israelWays m by omega)
  have p : k < j := by omega
  rw [ways (p.trans b)] at equal
  exact smaller h p (by exact lt_of_le_of_lt u (by decide : 500 < base)) equal
end Twin
