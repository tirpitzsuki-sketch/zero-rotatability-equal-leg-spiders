import Spider.PathDefs

namespace Spider.Paths

theorem hole_length {m h : Nat} {xs : List Nat}
    (hp : Hole m h xs) (hh : h ≤ m+2) : xs.length=2*m+2 := by
  have hm : m+h ∈ List.range (2*m+3) := List.mem_range.mpr (by omega)
  have he := hp.1.length_eq
  rw [List.length_erase_of_mem hm] at he
  simpa using he

theorem hole_label_bound {m h v : Nat} {xs : List Nat}
    (hp : Hole m h xs) (hh : h ≤ m+2) (hv : v ≤ 2*m+1) :
    xs.getD v 0 ≤ 2*m+2 ∧ xs.getD v 0 ≠ m+h := by
  have hm := getD_mem (xs := xs) (i := v) (by rw [hole_length hp hh]; omega) 0
  have hr := (List.nodup_range.mem_erase_iff).mp (hp.1.mem_iff.mp hm)
  have hb := List.mem_range.mp hr.2
  exact ⟨by omega, hr.1⟩

theorem hole_label_injective {m h v w : Nat} {xs : List Nat}
    (hp : Hole m h xs) (hh : h ≤ m+2) (hv : v ≤ 2*m+1) (hw : w ≤ 2*m+1)
    (heq : xs.getD v 0 = xs.getD w 0) : v=w := by
  apply nodup_getD_injective (hp.1.symm.nodup (List.nodup_range.erase _))
  · rw [hole_length hp hh]
    omega
  · rw [hole_length hp hh]
    omega
  · exact heq

theorem hole_label_coverage {m h y : Nat} {xs : List Nat}
    (hp : Hole m h xs) (hh : h ≤ m+2) (hy : y ≤ 2*m+2) (hne : y ≠ m+h) :
    ∃ v, v ≤ 2*m+1 ∧ xs.getD v 0 = y := by
  have hm : y ∈ xs := hp.1.mem_iff.mpr (List.nodup_range.mem_erase_iff.mpr
    ⟨hne, List.mem_range.mpr (by omega)⟩)
  obtain ⟨v, hv, hvy⟩ := List.getElem_of_mem hm
  refine ⟨v, ?_, ?_⟩
  · rw [hole_length hp hh] at hv
    omega
  · simpa [hv] using hvy

theorem hole_edge_bound {m h e : Nat} {xs : List Nat}
    (hp : Hole m h xs) (he : e < 2*m+1) :
    1 ≤ edgeDiff (2*m+1) xs e ∧ edgeDiff (2*m+1) xs e ≤ 2*m+2 ∧
      edgeDiff (2*m+1) xs e ≠ h := by
  have hm : edgeDiff (2*m+1) xs e ∈ edgeDiffs 1 (2*m+1) xs :=
    List.mem_map.mpr ⟨e, List.mem_range.mpr (by simpa using he), rfl⟩
  have hn : (List.range' 1 (2*m+2)).Nodup := List.nodup_range'
  have hr := hn.mem_erase_iff.mp (hp.2.1.mem_iff.mp hm)
  have hb := List.mem_range'_1.mp hr.2
  exact ⟨hb.1, by omega, hr.1⟩

theorem hole_edge_injective {m h e d : Nat} {xs : List Nat}
    (hp : Hole m h xs) (he : e < 2*m+1) (hd : d < 2*m+1)
    (hed : edgeDiff (2*m+1) xs e = edgeDiff (2*m+1) xs d) : e=d := by
  have hn : (List.range' 1 (2*m+2)).Nodup := List.nodup_range'
  apply nodup_getD_injective (hp.2.1.symm.nodup (hn.erase _))
  · simpa [edgeDiffs] using he
  · simpa [edgeDiffs] using hd
  · rw [edgeDiffs_getD xs (by simpa using he), edgeDiffs_getD xs (by simpa using hd)]
    exact hed

theorem hole_edge_coverage {m h y : Nat} {xs : List Nat}
    (hp : Hole m h xs) (hy0 : 1 ≤ y) (hy : y ≤ 2*m+2) (hne : y ≠ h) :
    ∃ e, e < 2*m+1 ∧ edgeDiff (2*m+1) xs e = y := by
  have hn : (List.range' 1 (2*m+2)).Nodup := List.nodup_range'
  have hm : y ∈ edgeDiffs 1 (2*m+1) xs := hp.2.1.mem_iff.mpr
    (hn.mem_erase_iff.mpr ⟨hne, List.mem_range'_1.mpr (by omega)⟩)
  obtain ⟨e, he, hey⟩ := List.mem_map.mp hm
  exact ⟨e, by simpa using List.mem_range.mp he, hey⟩

end Spider.Paths
