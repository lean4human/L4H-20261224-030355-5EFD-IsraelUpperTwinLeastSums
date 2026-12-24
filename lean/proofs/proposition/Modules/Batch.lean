import Trial
namespace Twin
def batch (a : ℕ) : List ℕ → Bool
| [] => true
| j::js => test a j && batch (a+1) js

def Verified (a b : ℕ) := ∀ i, a ≤ i → i < b → ∃ j, test i j = true

theorem verified (a b : ℕ) (js : List ℕ) (e : b = a+js.length)
    (h : batch a js = true) : Verified a b := by
  intro i u v
  induction js generalizing a with
  | nil => simp at e; omega
  | cons j js ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [List.length_cons] at e
    rcases u.eq_or_lt with t|t
    · subst i; exact ⟨j,h.1⟩
    exact ih (a+1) (by omega) h.2 t

theorem join {a b c : ℕ} (h : Verified a b) (g : Verified b c) : Verified a c := by
  intro i u v
  rcases lt_or_ge i b with t|t
  · exact h i u t
  exact g i t v
end Twin
