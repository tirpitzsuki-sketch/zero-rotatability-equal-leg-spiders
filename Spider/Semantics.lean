import Spider.Definitions

namespace Spider

theorem getD_mem {α : Type} {xs : List α} {i : Nat} (h : i < xs.length)
    (default : α) : xs.getD i default ∈ xs := by
  simpa [h] using (List.getElem_mem h)

theorem getD_map_valid {α β : Type} (f : α → β) {xs : List α} {i : Nat}
    (h : i < xs.length) (da : α) (db : β) :
    (xs.map f).getD i db = f (xs.getD i da) := by
  simp [h]

theorem graceful_label_bound {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {v : Nat} (hv : v ≤ k*l) :
    labels.getD v 0 ≤ k*l := by
  have hm := getD_mem (xs := labels) (i := v) (by rw [graceful_length h]; omega) 0
  have hr := h.1.mem_iff.mp hm
  simp only [List.mem_range] at hr
  omega

theorem graceful_label_coverage {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {x : Nat} (hx : x ≤ k*l) :
    ∃ v, v ≤ k*l ∧ labels.getD v 0 = x := by
  have hm : x ∈ labels := h.1.mem_iff.mpr (List.mem_range.mpr (by omega))
  obtain ⟨v, hv, heq⟩ := List.getElem_of_mem hm
  refine ⟨v, ?_, ?_⟩
  · rw [graceful_length h] at hv
    omega
  · simpa [hv] using heq

theorem graceful_edges_coverage {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {d : Nat} (hd : 1 ≤ d) (hdq : d ≤ k*l) :
    ∃ e, e < k*l ∧ edgeDiff l labels e = d := by
  have hm : d ∈ edgeDiffs k l labels := h.2.mem_iff.mpr (by
    simp only [List.mem_range'_1]
    omega)
  obtain ⟨e, he, hde⟩ := List.mem_map.mp hm
  exact ⟨e, List.mem_range.mp he, hde⟩

theorem nodup_getD_injective {xs : List Nat} (hn : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (h : xs.getD i 0 = xs.getD j 0) : i=j := by
  apply List.getElem?_inj hi hn
  have hs := congrArg some h
  simpa [hi, hj] using hs

theorem graceful_label_injective {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {i j : Nat} (hi : i ≤ k*l) (hj : j ≤ k*l)
    (hij : labels.getD i 0 = labels.getD j 0) : i=j := by
  apply nodup_getD_injective (h.1.symm.nodup List.nodup_range)
  · rw [graceful_length h]
    omega
  · rw [graceful_length h]
    omega
  · exact hij

theorem edgeDiffs_getD {k l e : Nat} (labels : List Nat) (he : e < k*l) :
    (edgeDiffs k l labels).getD e 0 = edgeDiff l labels e := by
  unfold edgeDiffs
  rw [getD_map_valid _ (by simpa using he) 0 0]
  simp [he]

theorem graceful_edge_bound {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {e : Nat} (he : e < k*l) :
    1 ≤ edgeDiff l labels e ∧ edgeDiff l labels e ≤ k*l := by
  have hm : edgeDiff l labels e ∈ edgeDiffs k l labels :=
    List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩
  have hr := List.mem_range'_1.mp (h.2.mem_iff.mp hm)
  omega

theorem graceful_edge_injective {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {e d : Nat} (he : e < k*l) (hd : d < k*l)
    (hed : edgeDiff l labels e = edgeDiff l labels d) : e=d := by
  apply nodup_getD_injective (h.2.symm.nodup (List.nodup_range'))
  · simpa [edgeDiffs] using he
  · simpa [edgeDiffs] using hd
  · rw [edgeDiffs_getD labels he, edgeDiffs_getD labels hd]
    exact hed

def complement (q : Nat) (labels : List Nat) : List Nat :=
  labels.map (fun x => q-x)

theorem complement_range_perm (q : Nat) :
    ((List.range (q+1)).map (fun x => q-x)).Perm (List.range (q+1)) := by
  have heq : (List.range (q+1)).reverse =
      (List.range (q+1)).map (fun x => q-x) := by
    simpa [List.range_eq_range'] using (List.reverse_range' (s := 0) (n := q+1))
  rw [← heq]
  exact List.reverse_perm _

theorem edgeDiff_complement {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) {e : Nat} (he : e < k*l) :
    edgeDiff l (complement (k*l) labels) e = edgeDiff l labels e := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hc : e+1 ≤ k*l := by omega
  have hp' : parent l e < labels.length := by rw [graceful_length h]; omega
  have hc' : e+1 < labels.length := by rw [graceful_length h]; omega
  unfold edgeDiff complement
  rw [getD_map_valid _ hp' 0 0, getD_map_valid _ hc' 0 0]
  exact adiff_complement (graceful_label_bound h hp) (graceful_label_bound h hc)

theorem graceful_complement {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) : Graceful k l (complement (k*l) labels) := by
  constructor
  · exact (h.1.map (fun x => k*l-x)).trans (complement_range_perm (k*l))
  · have heq : edgeDiffs k l (complement (k*l) labels) = edgeDiffs k l labels := by
      unfold edgeDiffs
      apply List.map_congr_left
      intro e he
      exact edgeDiff_complement h (List.mem_range.mp he)
    rw [heq]
    exact h.2

theorem zeroAt_of_zero_or_max {k l v : Nat} {labels : List Nat}
    (h : Graceful k l labels) (hv : v ≤ k*l)
    (hz : labels.getD v 0 = 0 ∨ labels.getD v 0 = k*l) : ZeroAt k l v := by
  rcases hz with hz | hz
  · exact ⟨labels, h, hz⟩
  · refine ⟨complement (k*l) labels, graceful_complement h, ?_⟩
    unfold complement
    rw [getD_map_valid _ (by rw [graceful_length h]; omega) 0 0, hz]
    simp

theorem strong_implies_zero {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (h : StronglyGraceful k l) : ZeroRotatable k l := by
  have hq : 0 < k*l := Nat.mul_pos hk hl
  intro v hv
  by_cases hz : v = 0
  · subst v
    obtain ⟨labels, hg, he⟩ := h 0 hq
    have ha := graceful_label_bound hg (v := 0) (by omega)
    have hb := graceful_label_bound hg (v := 1) (by omega)
    have hep : adiff (labels.getD 0 0) (labels.getD 1 0) = k*l := by
      simpa [edgeDiff, parent] using he
    have hend := max_edge_endpoints ha hb hep
    apply zeroAt_of_zero_or_max hg (by omega)
    rcases hend with hleft | hright
    · exact Or.inl hleft.1
    · exact Or.inr hright.1
  · obtain ⟨labels, hg, he⟩ := h (v-1) (by omega)
    have hv' : v-1+1 = v := by omega
    have hp : parent l (v-1) ≤ k*l := Nat.le_trans (parent_le l (v-1)) (by omega)
    have ha := graceful_label_bound hg hp
    have hb := graceful_label_bound hg hv
    have hep : adiff (labels.getD (parent l (v-1)) 0) (labels.getD v 0) = k*l := by
      simpa [edgeDiff, hv'] using he
    have hend := max_edge_endpoints ha hb hep
    apply zeroAt_of_zero_or_max hg hv
    rcases hend with hleft | hright
    · exact Or.inr hleft.2
    · exact Or.inl hright.2

end Spider
