import Target
namespace Twin
theorem first : israelLeast 1 12 := by
  left
  refine ⟨12,by decide,rfl,by decide +kernel,?_⟩
  have h : (List.range 12).all (fun k => decide (israelWays k ≠ 1)) = true := by decide +kernel
  intro k _ l
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr l))
theorem ex : israelTwinStarts 116 = [7,13,43] := by decide +kernel
end Twin
