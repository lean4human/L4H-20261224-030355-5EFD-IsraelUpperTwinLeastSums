import Target
import Packed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
namespace Twin

def Upper (p : ℕ) := p.Prime ∧ (p-2).Prime

theorem upper {p : ℕ} (h : Upper p) : 5 ≤ p ∧ (p = 5 ∨ ∃ i, p = 6*i+1) := by
  have a := h.1.two_le
  have b := h.2.two_le
  have divs : ∀ m : ℕ, m.Prime → (m = 2 ∨ m%2 ≠ 0) ∧ (m = 3 ∨ m%3 ≠ 0) := by
    intro m hm
    constructor
    · by_cases u : m%2 = 0
      · exact .inl (((Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero u)).resolve_left (by decide)).symm
      exact .inr u
    by_cases u : m%3 = 0
    · exact .inl (((Nat.dvd_prime hm).mp (Nat.dvd_of_mod_eq_zero u)).resolve_left (by decide)).symm
    exact .inr u
  have u := divs _ h.1
  have v := divs _ h.2
  refine ⟨by omega,?_⟩
  by_cases e : p = 5
  · exact .inl e
  have l : p%6=0 ∨ p%6=1 ∨ p%6=2 ∨ p%6=3 ∨ p%6=4 ∨ p%6=5 := by omega
  refine .inr ⟨p/6,?_⟩
  rcases l with l|l|l|l|l|l <;> omega

theorem upperAt (i : ℕ) : Upper (6*i+1) ↔ TwinAt i := by
  unfold Upper TwinAt
  rw [show 6*i+1-2 = 6*i-1 by omega]

theorem mem {m p : ℕ} : p ∈ israelTwinStarts m ↔
    ∃ q : ℕ, p+q=m ∧ p < q ∧ Upper p ∧ Upper q := by
  simp only [israelTwinStarts,List.mem_filter,List.mem_range,decide_eq_true_eq,Upper]
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨m-p,by omega,b,⟨c,d⟩,e,f⟩
  rintro ⟨q,rfl,b,⟨c,d⟩,e,f⟩
  rw [Nat.add_sub_cancel_left]
  exact ⟨by omega,b,c,d,e,f⟩

theorem unique (m : ℕ) : (israelTwinStarts m).Nodup := List.nodup_range.filter _

theorem special {m : ℕ} (h : 1 < israelWays m) : ∃ k, m = 6*k+2 := by
  unfold israelWays at h
  rw [← List.toFinset_card_of_nodup (unique _)] at h
  obtain ⟨p,a,q,b,e⟩ := Finset.one_lt_card.mp h
  obtain ⟨u,t,s,v,w⟩ := mem.mp (List.mem_toFinset.mp a)
  obtain ⟨z,f,g,r,y⟩ := mem.mp (List.mem_toFinset.mp b)
  obtain ⟨l,o⟩ := upper v
  obtain ⟨_,x⟩ := upper w
  obtain ⟨i,j⟩ := upper r
  obtain ⟨_,k⟩ := upper y
  rcases x with h|⟨u',h⟩
  · omega
  rcases k with h'|⟨z',h'⟩
  · omega
  rcases o with h''|⟨p',h''⟩
  · rcases j with h'''|⟨q',h'''⟩
    · omega
    exact ⟨q'+z',by omega⟩
  exact ⟨p'+u',by omega⟩
end Twin
