import Spider.BalancedOps
import Spider.TailRotation

/-!
# A minimum edge at each of four prescribed tail distances

All parameters satisfy `2≤v`, `offset<4`, and `2*v+6≤t`.
Small maximum-edge seeds are extended at the tail when needed, prepended
to the requested order, and reflected within the alpha classes.  Reflection
turns the tracked maximum difference into difference one at the same edge.
-/

namespace Spider.Paths

def HasBalancedMinimum (n a j : Nat) : Prop :=
  ∃ xs, Balanced n a xs ∧ j<2*n-1 ∧ edgeDiff (2*n-1) xs j=1

theorem reflect_maximum_to_minimum {n a j : Nat} (ha : a<n)
    (hmax : HasBalancedMaximum n a j) : HasBalancedMinimum n (n-1-a) j := by
  obtain ⟨xs, hb, hj, hm⟩ := hmax
  refine ⟨reflectLabels (n-1) (2*n-1) xs, balanced_reflect ha hb, hj, ?_⟩
  have hd := edgeDiff_reflect hb.1 hb.2.1 (e := j) (by simpa using hj)
  simp only [Nat.one_mul] at hd
  rw [hd, hm]
  omega

theorem minimum_from_maximum {m a j t v offset : Nat}
    (hm : 0<m) (ha : a<m) (hmt : m≤t) (hlegal : m-a≤t-m)
    (hsize : m=a+v+1) (hindex : j+2*v+offset+1=2*m)
    (hseed : HasBalancedMaximum m a j) :
    HasBalancedMinimum t v (2*t-1-(2*v+offset)) := by
  have hp := prependMaximum (t := t-m) hm ha hlegal hseed
  have hnorm : m+(t-m)=t := by omega
  rw [hnorm] at hp
  have hmin := reflect_maximum_to_minimum (by omega : a+(t-m)<t) hp
  have hanchor : t-1-(a+(t-m))=v := by omega
  have hpos : j+2*(t-m)=2*t-1-(2*v+offset) := by omega
  simpa only [hanchor, hpos] using hmin

namespace MinimumTailSeeds

theorem offset0 : HasBalancedMaximum 3 1 3 := by
  refine ⟨[1,3,2,5,0,4], ?_, ?_, ?_⟩ <;> decide

theorem offset1 : HasBalancedMaximum 2 0 0 := by
  refine ⟨[0,3,1,2], ?_, ?_, ?_⟩ <;> decide

theorem offset2 : HasBalancedMaximum 3 1 1 := by
  refine ⟨[1,5,0,3,2,4], ?_, ?_, ?_⟩ <;> decide

theorem offset0_v2 : HasBalancedMaximum 6 3 7 := by
  refine ⟨[3,6,5,7,2,8,4,11,0,10,1,9], ?_, ?_, ?_⟩ <;> decide

theorem offset2_v2 : HasBalancedMaximum 5 2 3 := by
  refine ⟨[2,8,1,9,0,5,4,6,3,7], ?_, ?_, ?_⟩ <;> decide

theorem fourth_v2 : HasBalancedMaximum 7 4 6 := by
  refine ⟨[4,7,6,8,1,12,0,13,3,9,5,10,2,11], ?_, ?_, ?_⟩ <;> decide

theorem fourth_v3 : HasBalancedMaximum 8 4 6 := by
  refine ⟨[4,8,7,9,6,13,0,15,1,10,5,11,3,14,2,12], ?_, ?_, ?_⟩ <;> decide

theorem fourth_v4 : HasBalancedMaximum 9 4 6 := by
  refine ⟨[4,10,8,9,6,14,0,17,1,16,5,12,7,11,2,15,3,13], ?_, ?_, ?_⟩ <;> decide

theorem fourth_v5 : HasBalancedMaximum 10 4 6 := by
  refine ⟨[4,11,9,10,7,15,0,19,1,18,2,13,8,12,6,16,3,17,5,14], ?_, ?_, ?_⟩ <;> decide

theorem fourth_v6 : HasBalancedMaximum 11 4 6 := by
  refine ⟨[4,12,9,11,10,14,0,21,1,20,2,19,3,18,5,17,6,16,7,13,8,15], ?_, ?_, ?_⟩ <;> decide

theorem fourth (v : Nat) (hv : 2≤v) : HasBalancedMaximum (v+5) 4 6 := by
  have hc : v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ 7≤v := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | hlarge
  · exact fourth_v2
  · exact fourth_v3
  · exact fourth_v4
  · exact fourth_v5
  · exact fourth_v6
  · have h := tailMaximum (n := 7) (t := v-2) (a := 4) (j := 6)
      (by decide) (by decide) (by omega) fourth_v2
    have heq : 7+(v-2)=v+5 := by omega
    simpa only [heq] using h

end MinimumTailSeeds

theorem minimum_tail_offset0 (t v : Nat) (hv : 2≤v) (ht : 2*v+6≤t) :
    HasBalancedMinimum t v (2*t-1-(2*v+0)) := by
  by_cases htwo : v=2
  · subst v
    exact minimum_from_maximum (m := 6) (a := 3) (j := 7)
      (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
      MinimumTailSeeds.offset0_v2
  · have h := tailMaximum (n := 3) (t := v-1) (a := 1) (j := 3)
      (by decide) (by decide) (by omega) MinimumTailSeeds.offset0
    have heq : 3+(v-1)=v+2 := by omega
    rw [heq] at h
    exact minimum_from_maximum (m := v+2) (a := 1) (j := 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

theorem minimum_tail_offset1 (t v : Nat) (hv : 2≤v) (ht : 2*v+6≤t) :
    HasBalancedMinimum t v (2*t-1-(2*v+1)) := by
  have h := tailMaximum (n := 2) (t := v-1) (a := 0) (j := 0)
    (by decide) (by decide) (by omega) MinimumTailSeeds.offset1
  have heq : 2+(v-1)=v+1 := by omega
  rw [heq] at h
  exact minimum_from_maximum (m := v+1) (a := 0) (j := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

theorem minimum_tail_offset2 (t v : Nat) (hv : 2≤v) (ht : 2*v+6≤t) :
    HasBalancedMinimum t v (2*t-1-(2*v+2)) := by
  by_cases htwo : v=2
  · subst v
    exact minimum_from_maximum (m := 5) (a := 2) (j := 3)
      (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
      MinimumTailSeeds.offset2_v2
  · have h := tailMaximum (n := 3) (t := v-1) (a := 1) (j := 1)
      (by decide) (by decide) (by omega) MinimumTailSeeds.offset2
    have heq : 3+(v-1)=v+2 := by omega
    rw [heq] at h
    exact minimum_from_maximum (m := v+2) (a := 1) (j := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

theorem minimum_tail_offset3 (t v : Nat) (hv : 2≤v) (ht : 2*v+6≤t) :
    HasBalancedMinimum t v (2*t-1-(2*v+3)) := by
  exact minimum_from_maximum (m := v+5) (a := 4) (j := 6)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (MinimumTailSeeds.fourth v hv)

/-- Complete four-offset minimum-tail family. -/
theorem minimum_tail (t v offset : Nat) (hv : 2≤v) (ho : offset<4)
    (ht : 2*v+6≤t) : HasBalancedMinimum t v (2*t-1-(2*v+offset)) := by
  have hc : offset=0 ∨ offset=1 ∨ offset=2 ∨ offset=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact minimum_tail_offset0 t v hv ht
  · exact minimum_tail_offset1 t v hv ht
  · exact minimum_tail_offset2 t v hv ht
  · exact minimum_tail_offset3 t v hv ht

end Spider.Paths
