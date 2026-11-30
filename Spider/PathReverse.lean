import Spider.PathDefs
import Spider.FiniteBijection

namespace Spider.Paths

theorem reverse_getD {l i : Nat} {xs : List Nat}
    (hlen : xs.length=l+1) (hi : i≤l) :
    xs.reverse.getD i 0=xs.getD (l-i) 0 := by
  have h := List.getElem?_reverse' (l := xs) (i := i) (j := l-i) (by omega)
  exact congrArg (fun x : Option Nat => x.getD 0) h

theorem path_edge_reverse {l e : Nat} {xs : List Nat}
    (hg : Graceful 1 l xs) (he : e<l) :
    edgeDiff l xs.reverse e=edgeDiff l xs (l-1-e) := by
  have hlen : xs.length=l+1 := by simpa using graceful_length hg
  have hd : l-1-e<l := by omega
  rw [path_edge xs.reverse he, path_edge xs hd,
    reverse_getD hlen (by omega), reverse_getD hlen (by omega)]
  have h0 : l-(e+1)=l-1-e := by omega
  have h1 : l-1-e+1=l-e := by omega
  rw [h0, h1]
  exact adiff_comm _ _

theorem path_reverse_graceful {l : Nat} {xs : List Nat}
    (hg : Graceful 1 l xs) : Graceful 1 l xs.reverse := by
  constructor
  · exact (List.reverse_perm xs).trans hg.1
  · unfold edgeDiffs
    simp only [Nat.one_mul]
    apply map_range_perm_range' l 1 (edgeDiff l xs.reverse)
    · intro e he
      rw [path_edge_reverse hg he]
      have h := graceful_edge_bound hg (e := l-1-e) (by simp; omega)
      simp only [Nat.one_mul] at h
      omega
    · intro e d he hd hed
      rw [path_edge_reverse hg he, path_edge_reverse hg hd] at hed
      have hi := graceful_edge_injective hg (e := l-1-e) (d := l-1-d)
        (by simp; omega) (by simp; omega) hed
      omega
    · intro y hy0 hy
      obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage hg hy0 (by simp; omega)
      simp only [Nat.one_mul] at hd
      refine ⟨l-1-d, by omega, ?_⟩
      rw [path_edge_reverse hg (by omega)]
      have hrev : l-1-(l-1-d)=d := by omega
      rw [hrev]
      exact hdy

theorem path_reverse_alpha {l cut : Nat} {xs : List Nat}
    (hg : Graceful 1 l xs) (ha : Alpha 1 l cut xs) : Alpha 1 l cut xs.reverse := by
  have hlen : xs.length=l+1 := by simpa using graceful_length hg
  intro e he
  have he' : e<l := by simpa using List.mem_range.mp he
  have hd : l-1-e<l := by omega
  have hc := ha (l-1-e) (by simpa using List.mem_range.mpr hd)
  rw [path_parent hd] at hc
  rw [path_parent he', reverse_getD hlen (by omega), reverse_getD hlen (by omega)]
  have h0 : l-(e+1)=l-1-e := by omega
  have h1 : l-1-e+1=l-e := by omega
  rw [h1] at hc
  rw [h0]
  exact hc.elim Or.inr Or.inl

theorem reverse_zeroAt {l v : Nat} (hv : v≤l) (hz : ZeroAt 1 l (l-v)) :
    ZeroAt 1 l v := by
  obtain ⟨xs, hg, hx⟩ := hz
  refine ⟨xs.reverse, path_reverse_graceful hg, ?_⟩
  rw [reverse_getD (by simpa using graceful_length hg) hv]
  exact hx

end Spider.Paths
