import Starts
import Half
namespace Twin
open Finset

theorem exactly (k : ℕ) :
    (israelTwinStarts (6*k+2)).toFinset = (lefts k).image (fun i => 6*i+1) := by
  ext p
  rw [List.mem_toFinset,mem,mem_image]
  constructor
  · rintro ⟨q,t,u,a,b⟩
    obtain ⟨l,c⟩ := upper a
    obtain ⟨_,e⟩ := upper b
    rcases e with e|⟨j,rfl⟩
    · omega
    rcases c with c|⟨i,rfl⟩
    · omega
    have x : k-i = j := by omega
    refine ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,rfl⟩
    rw [pair,x]
    exact ⟨by omega,(upperAt _).mp a,(upperAt _).mp b⟩
  rintro ⟨i,h,rfl⟩
  rw [lefts,mem_filter,mem_range,pair] at h
  exact ⟨6*(k-i)+1,by omega,by omega,(upperAt _).mpr h.2.2.1,(upperAt _).mpr h.2.2.2⟩

theorem ways {k : ℕ} (l : k < size) :
    israelWays (6*k+2) = digit (packed*packed) k / 2 := by
  unfold israelWays
  rw [← List.toFinset_card_of_nodup (unique _),exactly,unordered l,Finset.card_image_of_injOn]
  intro i _ j _ e
  dsimp at e
  omega
end Twin
