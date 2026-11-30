import Spider.FiniteBijection

namespace Spider.Paths

/-- Reverse the label order separately in the two alpha classes. -/
def alphaReflect (cut q x : Nat) : Nat :=
  if x ≤ cut then cut-x else q+cut+1-x

theorem alphaReflect_bound {cut q x : Nat} (hc : cut ≤ q) (hx : x ≤ q) :
    alphaReflect cut q x ≤ q := by
  unfold alphaReflect
  split <;> omega

theorem alphaReflect_low {cut q x : Nat} (hx : x ≤ cut) :
    alphaReflect cut q x ≤ cut := by
  simp only [alphaReflect, if_pos hx]
  omega

theorem alphaReflect_high {cut q x : Nat} (hx : cut < x) (hxq : x ≤ q) :
    cut < alphaReflect cut q x := by
  have hh : ¬x ≤ cut := by omega
  simp only [alphaReflect, if_neg hh]
  omega

theorem alphaReflect_involutive {cut q x : Nat} (hc : cut ≤ q) (hx : x ≤ q) :
    alphaReflect cut q (alphaReflect cut q x) = x := by
  by_cases hl : x ≤ cut
  · have hh := alphaReflect_low (q := q) hl
    simp only [alphaReflect, if_pos hl, if_pos hh]
    split <;> omega
  · have hh := alphaReflect_high (by omega : cut < x) hx
    simp only [alphaReflect, if_neg hl]
    split <;> omega

theorem alphaReflect_injective {cut q x y : Nat} (hc : cut ≤ q) (hx : x ≤ q) (hy : y ≤ q)
    (he : alphaReflect cut q x = alphaReflect cut q y) : x = y := by
  have hh := congrArg (alphaReflect cut q) he
  simpa only [alphaReflect_involutive hc hx, alphaReflect_involutive hc hy] using hh

theorem alphaReflect_surjective {cut q y : Nat} (hc : cut ≤ q) (hy : y ≤ q) :
    ∃ x, x ≤ q ∧ alphaReflect cut q x = y := by
  exact ⟨alphaReflect cut q y, alphaReflect_bound hc hy, alphaReflect_involutive hc hy⟩

theorem alphaReflect_crosses {cut q x y : Nat} (hx : x ≤ q) (hy : y ≤ q)
    (he : Crosses cut x y) : Crosses cut (alphaReflect cut q x) (alphaReflect cut q y) := by
  rcases he with ⟨hxlo, hyhi⟩ | ⟨hylo, hxhi⟩
  · exact Or.inl ⟨alphaReflect_low hxlo, alphaReflect_high hyhi hy⟩
  · exact Or.inr ⟨alphaReflect_low hylo, alphaReflect_high hxhi hx⟩

theorem alphaReflect_difference {cut q x y : Nat} (hx : x ≤ q) (hy : y ≤ q)
    (he : Crosses cut x y) :
    adiff (alphaReflect cut q x) (alphaReflect cut q y) = q+1-adiff x y := by
  unfold alphaReflect adiff
  rcases he with ⟨hxlo, hyhi⟩ | ⟨hylo, hxhi⟩
  · have hylo : ¬y ≤ cut := by omega
    simp only [if_pos hxlo, if_neg hylo]
    omega
  · have hxlo : ¬x ≤ cut := by omega
    simp only [if_pos hylo, if_neg hxlo]
    omega

def reflectLabels (cut q : Nat) (xs : List Nat) : List Nat := xs.map (alphaReflect cut q)

theorem alphaReflect_range_perm {cut q : Nat} (hc : cut ≤ q) :
    ((List.range (q+1)).map (alphaReflect cut q)).Perm (List.range (q+1)) := by
  apply map_range_perm_range
  · intro i hi
    have hh := alphaReflect_bound hc (x := i) (by omega)
    omega
  · intro i j hi hj he
    exact alphaReflect_injective hc (by omega) (by omega) he
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := alphaReflect_surjective hc (y := y) (by omega)
    exact ⟨x, by omega, hxy⟩

theorem reverse_differences_perm (q : Nat) :
    ((List.range' 1 q).map (fun d => q+1-d)).Perm (List.range' 1 q) := by
  have heq : ((List.range' 1 q).map (fun d => q+1-d)) =
      (List.range q).map (fun i => q+1-(1+i)) := by
    rw [List.range'_eq_map_range, List.map_map]
    rfl
  rw [heq]
  apply map_range_perm_range'
  · intro i hi
    dsimp
    omega
  · intro i j hi hj he
    omega
  · intro y hy hyq
    refine ⟨q-y, by omega, ?_⟩
    dsimp
    omega

theorem edgeDiff_reflect {k l cut e : Nat} {xs : List Nat}
    (hg : Graceful k l xs) (ha : Alpha k l cut xs) (he : e < k*l) :
    edgeDiff l (reflectLabels cut (k*l) xs) e = k*l+1-edgeDiff l xs e := by
  have hp := parent_le l e
  have hlen := graceful_length hg
  unfold edgeDiff reflectLabels
  rw [getD_map_valid _ (by omega) 0 0, getD_map_valid _ (by omega) 0 0]
  exact alphaReflect_difference
    (graceful_label_bound hg (by omega)) (graceful_label_bound hg (by omega))
    (ha e (List.mem_range.mpr he))

theorem reflect_graceful {k l cut : Nat} {xs : List Nat}
    (hc : cut ≤ k*l) (hg : Graceful k l xs) (ha : Alpha k l cut xs) :
    Graceful k l (reflectLabels cut (k*l) xs) := by
  constructor
  · exact (hg.1.map (alphaReflect cut (k*l))).trans (alphaReflect_range_perm hc)
  · have heq : edgeDiffs k l (reflectLabels cut (k*l) xs) =
        (edgeDiffs k l xs).map (fun d => k*l+1-d) := by
      unfold edgeDiffs
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      exact edgeDiff_reflect hg ha (List.mem_range.mp he)
    rw [heq]
    exact (hg.2.map (fun d => k*l+1-d)).trans (reverse_differences_perm (k*l))

theorem reflect_alpha {k l cut : Nat} {xs : List Nat}
    (hg : Graceful k l xs) (ha : Alpha k l cut xs) :
    Alpha k l cut (reflectLabels cut (k*l) xs) := by
  intro e he
  have he' := List.mem_range.mp he
  have hp := parent_le l e
  have hlen := graceful_length hg
  unfold reflectLabels
  rw [getD_map_valid _ (by omega) 0 0, getD_map_valid _ (by omega) 0 0]
  exact alphaReflect_crosses
    (graceful_label_bound hg (by omega)) (graceful_label_bound hg (by omega)) (ha e he)

end Spider.Paths
