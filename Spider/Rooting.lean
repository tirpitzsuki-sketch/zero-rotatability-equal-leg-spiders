import Spider.RootingDefs

/-!
# Explicit rooting of the actual equal-leg spider

For a noncentral root, exactly the edges on its own center-to-root path are
reversed.  This yields a bijection from edges to nonroot vertices.  The parity
is computed from ordinary arm depth and is shifted so that the root is even.
-/

namespace Spider.Subdivision

def rootStart (l root : Nat) : Nat := ((root - 1) / l) * l

theorem rootStart_decomposition (l root : Nat) :
    rootStart l root + (root - 1) % l = root - 1 := by
  simpa [rootStart, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div (root - 1) l

theorem rootStart_mod (l root : Nat) : rootStart l root % l = 0 := by
  simp [rootStart]

theorem rootStart_bounds (l root : Nat) (hl : 0 < l) (hr : 0 < root) :
    rootStart l root < root ∧ root ≤ rootStart l root + l := by
  have hd := rootStart_decomposition l root
  have hm := Nat.mod_lt (root - 1) hl
  omega

theorem between_rootStart_mod (l root e : Nat) (hl : 0 < l) (hr : 0 < root)
    (he₀ : rootStart l root < e) (he₁ : e < root) : e % l ≠ 0 := by
  have hb := rootStart_bounds l root hl hr
  have heform : e = rootStart l root + (e - rootStart l root) := by omega
  have hsmall : e - rootStart l root < l := by omega
  have hmod : e % l = e - rootStart l root := by
    rw [heform]
    simpa [rootStart] using
      (Nat.mul_add_mod_of_lt (a := (root - 1) / l) hsmall)
  omega

def rootChild (l root e : Nat) : Nat :=
  if root = 0 then e + 1
  else if e = rootStart l root then 0
  else if rootStart l root < e ∧ e < root then e
  else e + 1

/-- Inverse edge index of a nonroot vertex. -/
def rootEdge (l root v : Nat) : Nat :=
  if root = 0 then v - 1
  else if v = 0 then rootStart l root
  else if rootStart l root < v ∧ v < root then v
  else v - 1

theorem rootChild_endpoint (l root e : Nat) (hl : 0 < l) :
    rootChild l root e = parent l e ∨ rootChild l root e = e + 1 := by
  by_cases hr : root = 0
  · simp [rootChild, hr]
  · have hrpos : 0 < root := by omega
    by_cases he : e = rootStart l root
    · left
      simp [rootChild, hr, he, parent, rootStart_mod]
    · by_cases hmiddle : rootStart l root < e ∧ e < root
      · left
        have hmod := between_rootStart_mod l root e hl hrpos hmiddle.1 hmiddle.2
        simp [rootChild, hr, he, hmiddle, parent, hmod]
      · right
        simp [rootChild, hr, he, hmiddle]

theorem rootChild_ne_root (l root e : Nat) (hl : 0 < l) : rootChild l root e ≠ root := by
  by_cases hr : root = 0
  · simp [rootChild, hr]
  · have hs := (rootStart_bounds l root hl (by omega)).1
    simp only [rootChild, hr, if_false]
    split <;> (try split) <;> omega

theorem rootEdge_rootChild (l root e : Nat) (hl : 0 < l) :
    rootEdge l root (rootChild l root e) = e := by
  by_cases hr : root = 0
  · simp [rootEdge, rootChild, hr]
  · have hs := (rootStart_bounds l root hl (by omega)).1
    simp only [rootEdge, rootChild, hr, if_false]
    split <;> split <;> (try split) <;> (try split) <;> omega

theorem rootChild_rootEdge (l root v : Nat) (hl : 0 < l) (hv : v ≠ root) :
    rootChild l root (rootEdge l root v) = v := by
  by_cases hr : root = 0
  · simp only [rootEdge, rootChild, hr, if_true]
    omega
  · have hs := (rootStart_bounds l root hl (by omega)).1
    simp only [rootEdge, rootChild, hr, if_false]
    split <;> split <;> (try split) <;> (try split) <;> omega

theorem rootChild_injective (l root e d : Nat) (hl : 0 < l)
    (heq : rootChild l root e = rootChild l root d) : e = d := by
  have h := congrArg (rootEdge l root) heq
  rw [rootEdge_rootChild l root e hl, rootEdge_rootChild l root d hl] at h
  exact h

theorem rootEdge_bound (k l root v : Nat) (hl : 0 < l) (hr : root ≤ k * l)
    (hv : v ≤ k * l) (hne : v ≠ root) : rootEdge l root v < k * l := by
  by_cases hr₀ : root = 0
  · simp only [rootEdge, hr₀, if_true]
    omega
  · have hs := (rootStart_bounds l root hl (by omega)).1
    simp only [rootEdge, hr₀, if_false]
    split <;> (try split) <;> omega

theorem rootChild_surjective (k l root v : Nat) (hl : 0 < l) (hr : root ≤ k * l)
    (hv : v ≤ k * l) (hne : v ≠ root) :
    ∃ e, e < k * l ∧ rootChild l root e = v := by
  exact ⟨rootEdge l root v, rootEdge_bound k l root v hl hr hv hne,
    rootChild_rootEdge l root v hl hne⟩

def armDepth (l v : Nat) : Nat := if v = 0 then 0 else (v - 1) % l + 1

theorem pred_mod_step (l e : Nat) (hl : 0 < l) (he : e % l ≠ 0) :
    (e - 1) % l + 1 = e % l := by
  have hepos : 0 < e := by
    by_cases hz : e = 0
    · simp [hz] at he
    · omega
  have hsmall := Nat.mod_lt (e - 1) hl
  have hmod : e % l = ((e - 1) % l + 1) % l := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  have hnot : (e - 1) % l + 1 ≠ l := by
    intro h
    rw [h] at hmod
    simp at hmod
    exact he hmod
  have hlt : (e - 1) % l + 1 < l := by omega
  rw [Nat.mod_eq_of_lt hlt] at hmod
  exact hmod.symm

theorem armDepth_edge (l e : Nat) (hl : 0 < l) :
    armDepth l (e + 1) = armDepth l (parent l e) + 1 := by
  by_cases he : e % l = 0
  · simp [armDepth, parent, he]
  · have hepos : e ≠ 0 := by
      intro h
      simp [h] at he
    have hstep := pred_mod_step l e hl he
    simp only [parent, he, if_false, armDepth, hepos, if_false,
      Nat.add_one_ne_zero, Nat.add_sub_cancel]
    omega

def rootEven (l root v : Nat) : Bool :=
  decide (armDepth l v % 2 = armDepth l root % 2)

theorem rootEven_root (l root : Nat) : rootEven l root root = true := by
  simp [rootEven]

theorem rootEven_opposite (l root e : Nat) (hl : 0 < l) :
    rootEven l root (parent l e) = !(rootEven l root (e + 1)) := by
  have hdepth := armDepth_edge l e hl
  apply Bool.eq_iff_iff.mpr
  simp [rootEven]
  omega

/-- Concrete rooting, with no graph-theoretic existence assumption. -/
def spiderRooting (k l root : Nat) (hl : 0 < l) (hr : root ≤ k * l) : Rooting k l root where
  child := rootChild l root
  even := rootEven l root
  root_bound := hr
  root_even := rootEven_root l root
  opposite := fun e _ => rootEven_opposite l root e hl
  child_endpoint := fun e _ => rootChild_endpoint l root e hl
  child_ne_root := fun e _ => rootChild_ne_root l root e hl
  child_injective := fun e d _ _ h => rootChild_injective l root e d hl h
  child_surjective := fun v hv hne => rootChild_surjective k l root v hl hr hv hne

end Spider.Subdivision
