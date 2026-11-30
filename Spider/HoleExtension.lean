import Spider.HolePaths
import Spider.OddPaths
import Spider.Extension

namespace Spider.Paths

def holeExtendFn (m t : Nat) (xs bs : List Nat) (i : Nat) : Nat :=
  if i ≤ 2*m+1 then xs.getD i 0+t
  else Extension.shift (t-1) (2*m+3) (bs.getD (i-(2*m+2)) 0)

section HoleExtension

variable {m h t : Nat} {xs bs : List Nat}
variable (hh : 1 ≤ h) (hhm : h ≤ m+2) (ht : h ≤ t)
variable (hp : Hole m h xs) (hb : Balanced t (t-h) bs)

local notation "HF" => holeExtendFn m t xs bs
local notation "L" => 2*(m+t)+1
local notation "TOP" => 2*(m+t)+2
local notation "SH" => Extension.shift (t-1) (2*m+3)

include hh hhm ht hp hb in
theorem holeExtend_bound {i : Nat} (hi : i ≤ L) : HF i ≤ TOP ∧ HF i ≠ m+t+h := by
  unfold holeExtendFn
  split
  · have hx := hole_label_bound hp hhm (v := i) (by omega)
    omega
  · have hx := balanced_value_bound hb (i := i-(2*m+2)) (by omega)
    have hs := Extension.shift_bound (cut := t-1) (h := 2*m+3) (q := 2*t-1) (by omega : bs.getD (i-(2*m+2)) 0 ≤ 2*t-1)
    have ho := Extension.shift_outside_gap (t-1) (2*m+3) (bs.getD (i-(2*m+2)) 0)
    omega

include hh hhm ht hp hb in
theorem holeExtend_injective {i j : Nat} (hi : i ≤ L) (hj : j ≤ L) (he : HF i = HF j) : i=j := by
  unfold holeExtendFn at he
  split at he
  · split at he
    · exact hole_label_injective hp hhm (by omega) (by omega) (by omega)
    · have hx := hole_label_bound hp hhm (v := i) (by omega)
      have ho := Extension.shift_outside_gap (t-1) (2*m+3) (bs.getD (j-(2*m+2)) 0)
      omega
  · split at he
    · have hx := hole_label_bound hp hhm (v := j) (by omega)
      have ho := Extension.shift_outside_gap (t-1) (2*m+3) (bs.getD (i-(2*m+2)) 0)
      omega
    · have hx := Extension.shift_injective he
      have hi' := balanced_value_injective hb (i := i-(2*m+2)) (j := j-(2*m+2))
        (by omega) (by omega) hx
      omega

include hh hhm ht hp hb in
theorem holeExtend_surjective {y : Nat} (hy : y ≤ TOP) (hne : y ≠ m+t+h) :
    ∃ i, i ≤ L ∧ HF i = y := by
  by_cases hlo : y < t
  · obtain ⟨j, hj, hjy⟩ := balanced_value_coverage hb (x := y) (by omega)
    refine ⟨j+(2*m+2), by omega, ?_⟩
    have hi : ¬ j+(2*m+2) ≤ 2*m+1 := by omega
    have hj' : j+(2*m+2)-(2*m+2) = j := by omega
    have hy' : y ≤ t-1 := by omega
    simp only [holeExtendFn, if_neg hi, hj', hjy, Extension.shift, if_pos hy']
  · by_cases hhi : 2*m+t+2 < y
    · obtain ⟨j, hj, hjy⟩ := balanced_value_coverage hb (x := y-(2*m+3)) (by omega)
      refine ⟨j+(2*m+2), by omega, ?_⟩
      have hi : ¬ j+(2*m+2) ≤ 2*m+1 := by omega
      have hj' : j+(2*m+2)-(2*m+2) = j := by omega
      have hy' : ¬ y-(2*m+3) ≤ t-1 := by omega
      simp only [holeExtendFn, if_neg hi, hj', hjy, Extension.shift, if_neg hy']
      omega
    · obtain ⟨i, hi, hiy⟩ := hole_label_coverage hp hhm (y := y-t) (by omega) (by omega)
      refine ⟨i, by omega, ?_⟩
      simp only [holeExtendFn, if_pos hi, hiy]
      omega

include hp in
theorem holeExtend_old_difference {e : Nat} (he : e < 2*m+1) :
    adiff (HF e) (HF (e+1)) = edgeDiff (2*m+1) xs e := by
  have he0 : e ≤ 2*m+1 := by omega
  have he1 : e+1 ≤ 2*m+1 := by omega
  rw [path_edge xs he]
  simp only [holeExtendFn, if_pos he0, if_pos he1]
  exact adiff_add _ _ t

include hp in
theorem holeExtend_old_end : HF (2*m+1) = 2*m+3-h+t := by
  simp only [holeExtendFn, Nat.le_refl, if_true, hp.2.2.2.2]

include hh ht hb in
theorem holeExtend_new_start : HF (2*m+2) = t-h := by
  have hi : ¬ 2*m+2 ≤ 2*m+1 := by omega
  have hx : t-h ≤ t-1 := by omega
  simp only [holeExtendFn, if_neg hi, Nat.sub_self, hb.2.2.1, Extension.shift, if_pos hx]

include hh hhm ht hp hb in
theorem holeExtend_bridge : adiff (HF (2*m+1)) (HF (2*m+2)) = 2*m+3 := by
  rw [holeExtend_old_end hp, holeExtend_new_start hh ht hb]
  unfold adiff
  omega

include hh ht hb in
theorem holeExtend_new_difference {e : Nat} (he : 2*m+1 < e) (heq : e < L) :
    adiff (HF e) (HF (e+1)) = edgeDiff (2*t-1) bs (e-(2*m+2)) + (2*m+3) := by
  have hi : e-(2*m+2) < 2*t-1 := by omega
  have hcross := hb.2.1 (e-(2*m+2)) (by simpa using hi)
  rw [path_parent hi] at hcross
  have he0 : ¬ e ≤ 2*m+1 := by omega
  have he1 : ¬ e+1 ≤ 2*m+1 := by omega
  have hi1 : e+1-(2*m+2) = e-(2*m+2)+1 := by omega
  simp only [holeExtendFn, if_neg he0, if_neg he1, hi1]
  rw [path_edge bs hi]
  exact Extension.shift_cross_difference hcross

include hh hhm ht hp hb in
theorem holeExtend_edges_bound {e : Nat} (he : e < L) :
    1 ≤ adiff (HF e) (HF (e+1)) ∧ adiff (HF e) (HF (e+1)) ≤ TOP ∧
      adiff (HF e) (HF (e+1)) ≠ h := by
  by_cases hlo : e < 2*m+1
  · rw [holeExtend_old_difference hp hlo]
    have hx := hole_edge_bound hp hlo
    omega
  · by_cases hc : e = 2*m+1
    · have hc' : e+1 = 2*m+2 := by omega
      rw [hc, show 2*m+1+1 = 2*m+2 by omega, holeExtend_bridge hh hhm ht hp hb]
      omega
    · rw [holeExtend_new_difference hh ht hb (by omega) he]
      have hx := balanced_difference_bound hb (e := e-(2*m+2)) (by omega)
      omega

include hh hhm ht hp hb in
theorem holeExtend_edges_injective {e d : Nat} (he : e < L) (hd : d < L)
    (heq : adiff (HF e) (HF (e+1)) = adiff (HF d) (HF (d+1))) : e=d := by
  by_cases hep : e < 2*m+1
  · rw [holeExtend_old_difference hp hep] at heq
    have hx := hole_edge_bound hp hep
    by_cases hdp : d < 2*m+1
    · rw [holeExtend_old_difference hp hdp] at heq
      exact hole_edge_injective hp hep hdp heq
    · by_cases hdc : d = 2*m+1
      · rw [hdc, show 2*m+1+1 = 2*m+2 by omega, holeExtend_bridge hh hhm ht hp hb] at heq
        omega
      · rw [holeExtend_new_difference hh ht hb (by omega) hd] at heq
        have hb' := balanced_difference_bound hb (e := d-(2*m+2)) (by omega)
        omega
  · by_cases hec : e = 2*m+1
    · rw [hec, show 2*m+1+1 = 2*m+2 by omega, holeExtend_bridge hh hhm ht hp hb] at heq
      by_cases hdp : d < 2*m+1
      · rw [holeExtend_old_difference hp hdp] at heq
        have hx := hole_edge_bound hp hdp
        omega
      · by_cases hdc : d = 2*m+1
        · omega
        · rw [holeExtend_new_difference hh ht hb (by omega) hd] at heq
          have hb' := balanced_difference_bound hb (e := d-(2*m+2)) (by omega)
          omega
    · rw [holeExtend_new_difference hh ht hb (by omega) he] at heq
      have hb' := balanced_difference_bound hb (e := e-(2*m+2)) (by omega)
      by_cases hdp : d < 2*m+1
      · rw [holeExtend_old_difference hp hdp] at heq
        have hx := hole_edge_bound hp hdp
        omega
      · by_cases hdc : d = 2*m+1
        · rw [hdc, show 2*m+1+1 = 2*m+2 by omega, holeExtend_bridge hh hhm ht hp hb] at heq
          omega
        · rw [holeExtend_new_difference hh ht hb (by omega) hd] at heq
          have hed : edgeDiff (2*t-1) bs (e-(2*m+2)) = edgeDiff (2*t-1) bs (d-(2*m+2)) := by omega
          have hi := Subdivision.graceful_edge_injective hb.1
            (e := e-(2*m+2)) (d := d-(2*m+2)) (by simp; omega) (by simp; omega) hed
          omega

include hh hhm ht hp hb in
theorem holeExtend_edges_surjective {y : Nat} (hy0 : 1 ≤ y) (hy : y ≤ TOP) (hne : y ≠ h) :
    ∃ e, e < L ∧ adiff (HF e) (HF (e+1)) = y := by
  by_cases hlo : y ≤ 2*m+2
  · obtain ⟨e, he, hey⟩ := hole_edge_coverage hp hy0 hlo hne
    refine ⟨e, by omega, ?_⟩
    rw [holeExtend_old_difference hp he, hey]
  · by_cases hmid : y = 2*m+3
    · refine ⟨2*m+1, by omega, ?_⟩
      rw [show 2*m+1+1 = 2*m+2 by omega, holeExtend_bridge hh hhm ht hp hb, hmid]
    · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage hb.1 (d := y-(2*m+3)) (by omega) (by simp; omega)
      simp only [Nat.one_mul] at hd
      refine ⟨d+(2*m+2), by omega, ?_⟩
      rw [holeExtend_new_difference hh ht hb (by omega) (by omega)]
      have hi : d+(2*m+2)-(2*m+2) = d := by omega
      rw [hi, hdy]
      omega

include hh hhm ht hp hb in
theorem holeExtend_crosses {e : Nat} (he : e < L) : Crosses (m+t) (HF e) (HF (e+1)) := by
  by_cases hlo : e < 2*m+1
  · have he0 : e ≤ 2*m+1 := by omega
    have he1 : e+1 ≤ 2*m+1 := by omega
    have hc := hp.2.2.1 e (by simpa using hlo)
    rw [path_parent hlo] at hc
    simp only [holeExtendFn, if_pos he0, if_pos he1]
    unfold Crosses at *
    omega
  · by_cases hec : e = 2*m+1
    · rw [hec, show 2*m+1+1 = 2*m+2 by omega, holeExtend_old_end hp, holeExtend_new_start hh ht hb]
      unfold Crosses
      omega
    · have hi : e-(2*m+2) < 2*t-1 := by omega
      have hc := hb.2.1 (e-(2*m+2)) (by simpa using hi)
      rw [path_parent hi] at hc
      have he0 : ¬ e ≤ 2*m+1 := by omega
      have he1 : ¬ e+1 ≤ 2*m+1 := by omega
      have hi1 : e+1-(2*m+2) = e-(2*m+2)+1 := by omega
      simp only [holeExtendFn, if_neg he0, if_neg he1, hi1]
      unfold Extension.shift Crosses at *
      split <;> split <;> omega

include hh hhm ht hp hb in
theorem holeExtend_correct : Hole (m+t) h (labelsFrom L HF) := by
  apply hole_of_bijections
  · intro i hi
    exact holeExtend_bound hh hhm ht hp hb hi
  · intro i j hi hj he
    exact holeExtend_injective hh hhm ht hp hb hi hj he
  · intro y hy hne
    exact holeExtend_surjective hh hhm ht hp hb hy hne
  · intro e he
    exact holeExtend_edges_bound hh hhm ht hp hb he
  · intro e d he hd hed
    exact holeExtend_edges_injective hh hhm ht hp hb he hd hed
  · intro y hy0 hy hne
    exact holeExtend_edges_surjective hh hhm ht hp hb hy0 hy hne
  · intro e he
    exact holeExtend_crosses hh hhm ht hp hb he
  · simp only [holeExtendFn, Nat.zero_le, if_true, hp.2.2.2.1]
  · have hi : ¬ L ≤ 2*m+1 := by omega
    have hj : L-(2*m+2) = 2*t-1 := by omega
    have hs : ¬ t+(t-h) ≤ t-1 := by omega
    simp only [holeExtendFn, if_neg hi, hj, hb.2.2.2, Extension.shift, if_neg hs]
    omega

end HoleExtension

theorem hasHole_extend {m h t : Nat} (hh : 1 ≤ h) (hhm : h ≤ m+2) (ht : h ≤ t)
    (hp : HasHole m h) : HasHole (m+t) h := by
  obtain ⟨xs, hxs⟩ := hp
  obtain ⟨bs, hbs⟩ := hasBalanced t (t-h) (by omega) (by omega)
  exact ⟨_, holeExtend_correct hh hhm ht hxs hbs⟩

theorem hasHole_upper (m h : Nat) (hh : 3 ≤ h) (hm : 5*h/2-2 ≤ m) : HasHole m h := by
  have hc := hasHole_critical h hh
  have hbase : h ≤ (3*h/2-2)+2 := by omega
  have hinc : h ≤ m-(3*h/2-2) := by omega
  have he := hasHole_extend (m := 3*h/2-2) (h := h) (t := m-(3*h/2-2)) (by omega) hbase hinc hc
  have hs : (3*h/2-2)+(m-(3*h/2-2)) = m := by omega
  simpa only [hs] using he

end Spider.Paths
