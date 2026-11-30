import Spider.Subdivision
import Spider.Rooting

/-!
# Actual threefold subdivision of a numbered spider

The old vertex v is placed at 3v.  Each old edge e receives vertices 3e+1
and 3e+2.  Their order is determined by the concrete rooted orientation.
-/

namespace Spider.Subdivision

def tripleNearIndex (child : Nat → Nat) (e : Nat) : Nat :=
  if child e = e + 1 then 3 * e + 1 else 3 * e + 2

def tripleMidIndex (child : Nat → Nat) (e : Nat) : Nat :=
  if child e = e + 1 then 3 * e + 2 else 3 * e + 1

def tripleFn (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (i : Nat) : Nat :=
  if i % 3 = 0 then tripleOld (even (i / 3)) (f (i / 3))
  else if i = tripleNearIndex child (i / 3) then
    tripleNear (even (child (i / 3))) (f (child (i / 3)))
  else tripleMiddle q (f (child (i / 3)))

theorem tripleFn_old (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (v : Nat) :
    tripleFn q f child even (3 * v) = tripleOld (even v) (f v) := by
  simp [tripleFn, Nat.mul_comm]

theorem tripleFn_near (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (e : Nat) :
    tripleFn q f child even (tripleNearIndex child e) =
      tripleNear (even (child e)) (f (child e)) := by
  have hd : tripleNearIndex child e / 3 = e := by
    dsimp [tripleNearIndex]
    split <;> omega
  have hm : tripleNearIndex child e % 3 ≠ 0 := by
    dsimp [tripleNearIndex]
    split <;> omega
  simp [tripleFn, hd, hm]

theorem tripleFn_mid (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (e : Nat) :
    tripleFn q f child even (tripleMidIndex child e) = tripleMiddle q (f (child e)) := by
  have hd : tripleMidIndex child e / 3 = e := by
    dsimp [tripleMidIndex]
    split <;> omega
  have hm : tripleMidIndex child e % 3 ≠ 0 := by
    dsimp [tripleMidIndex]
    split <;> omega
  have hne : tripleMidIndex child e ≠ tripleNearIndex child e := by
    dsimp [tripleMidIndex, tripleNearIndex]
    split <;> omega
  simp [tripleFn, hd, hm, hne]

theorem tripleNearIndex_bound (q : Nat) (child : Nat → Nat) (e : Nat) (he : e < q) :
    tripleNearIndex child e ≤ 3 * q := by
  dsimp [tripleNearIndex]
  split <;> omega

theorem tripleMidIndex_bound (q : Nat) (child : Nat → Nat) (e : Nat) (he : e < q) :
    tripleMidIndex child e ≤ 3 * q := by
  dsimp [tripleMidIndex]
  split <;> omega

theorem triple_vertex_cases (q : Nat) (child : Nat → Nat) (i : Nat) (hi : i ≤ 3 * q) :
    (∃ v, v ≤ q ∧ i = 3 * v) ∨
      (∃ e, e < q ∧ i = tripleNearIndex child e) ∨
      (∃ e, e < q ∧ i = tripleMidIndex child e) := by
  by_cases hm : i % 3 = 0
  · left
    exact ⟨i / 3, by omega, by omega⟩
  · by_cases hn : i = tripleNearIndex child (i / 3)
    · exact Or.inr (Or.inl ⟨i / 3, by omega, hn⟩)
    · right; right
      refine ⟨i / 3, by omega, ?_⟩
      dsimp [tripleNearIndex] at hn
      dsimp [tripleMidIndex]
      split <;> simp_all only [if_true, if_false] <;> omega

def tripleOldSlot (even : Bool) : Nat := if even then 0 else 2
def tripleNearSlot (even : Bool) : Nat := if even then 2 else 0

theorem tripleOld_asLabel (q t : Nat) (even : Bool) :
    tripleOld even t = tripleLabel q t (tripleOldSlot even) := by
  cases even <;> simp [tripleOld, tripleOldSlot, tripleLabel]

theorem tripleNear_asLabel (q t : Nat) (even : Bool) :
    tripleNear even t = tripleLabel q t (tripleNearSlot even) := by
  cases even <;> simp [tripleNear, tripleNearSlot, tripleLabel]

theorem tripleMiddle_asLabel (q t : Nat) : tripleMiddle q t = tripleLabel q t 1 := by
  simp [tripleMiddle, tripleLabel]

theorem tripleOldSlot_bound (even : Bool) : tripleOldSlot even ≤ 2 := by
  cases even <;> decide

theorem tripleNearSlot_bound (even : Bool) : tripleNearSlot even ≤ 2 := by
  cases even <;> decide

section TripleLabels

variable {k l root : Nat} {labels : List Nat}
variable (hg : Graceful k l labels) (R : Rooting k l root) (hz : labels.getD root 0 = 0)

local notation "TF" => tripleFn (k*l) (fun v => labels.getD v 0) R.child R.even

include hz in
theorem tripleFn_root : TF (3 * root) = 0 := by
  rw [tripleFn_old, R.root_even, hz]
  simp [tripleOld]

include hg hz

theorem tripleFn_old_bound {v : Nat} (hv : v ≤ k*l) (hne : v ≠ root) :
    1 ≤ TF (3*v) ∧ TF (3*v) ≤ 3*(k*l) := by
  rw [tripleFn_old, (tripleOld_asLabel (k*l))]
  exact tripleLabel_bound (graceful_nonroot_positive hg R.root_bound hz hv hne)
    (graceful_label_bound hg hv) (tripleOldSlot_bound _)

theorem tripleFn_near_bound {e : Nat} (he : e < k*l) :
    1 ≤ TF (tripleNearIndex R.child e) ∧ TF (tripleNearIndex R.child e) ≤ 3*(k*l) := by
  have hc := R.child_bound he
  rw [tripleFn_near, (tripleNear_asLabel (k*l))]
  exact tripleLabel_bound
    (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
    (graceful_label_bound hg hc) (tripleNearSlot_bound _)

theorem tripleFn_mid_bound {e : Nat} (he : e < k*l) :
    1 ≤ TF (tripleMidIndex R.child e) ∧ TF (tripleMidIndex R.child e) ≤ 3*(k*l) := by
  have hc := R.child_bound he
  rw [tripleFn_mid, tripleMiddle_asLabel]
  exact tripleLabel_bound
    (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
    (graceful_label_bound hg hc) (by decide)

theorem tripleFn_old_injective {v w : Nat} (hv : v ≤ k*l) (hw : w ≤ k*l)
    (he : TF (3*v) = TF (3*w)) : v = w := by
  by_cases hvr : v = root
  · subst v
    by_cases hwr : w = root
    · exact hwr.symm
    · have hb := tripleFn_old_bound hg R hz hw hwr
      rw [tripleFn_root R hz] at he
      omega
  · by_cases hwr : w = root
    · subst w
      have hb := tripleFn_old_bound hg R hz hv hvr
      rw [tripleFn_root R hz] at he
      omega
    · rw [tripleFn_old, tripleFn_old, (tripleOld_asLabel (k*l)), (tripleOld_asLabel (k*l))] at he
      have ht := tripleLabel_injective
        (graceful_nonroot_positive hg R.root_bound hz hv hvr) (graceful_label_bound hg hv)
        (graceful_nonroot_positive hg R.root_bound hz hw hwr) (graceful_label_bound hg hw)
        (tripleOldSlot_bound _) (tripleOldSlot_bound _) he
      exact graceful_label_injective hg hv hw ht.1

theorem tripleFn_near_injective {e d : Nat} (he : e < k*l) (hd : d < k*l)
    (heq : TF (tripleNearIndex R.child e) = TF (tripleNearIndex R.child d)) : e = d := by
  have hce := R.child_bound he
  have hcd := R.child_bound hd
  rw [tripleFn_near, tripleFn_near, (tripleNear_asLabel (k*l)), (tripleNear_asLabel (k*l))] at heq
  have ht := tripleLabel_injective
    (graceful_nonroot_positive hg R.root_bound hz hce (R.child_ne_root e he))
    (graceful_label_bound hg hce)
    (graceful_nonroot_positive hg R.root_bound hz hcd (R.child_ne_root d hd))
    (graceful_label_bound hg hcd) (tripleNearSlot_bound _) (tripleNearSlot_bound _) heq
  exact R.child_injective e d he hd (graceful_label_injective hg hce hcd ht.1)

theorem tripleFn_mid_injective {e d : Nat} (he : e < k*l) (hd : d < k*l)
    (heq : TF (tripleMidIndex R.child e) = TF (tripleMidIndex R.child d)) : e = d := by
  have hce := R.child_bound he
  have hcd := R.child_bound hd
  rw [tripleFn_mid, tripleFn_mid, tripleMiddle_asLabel, tripleMiddle_asLabel] at heq
  have ht := tripleLabel_injective
    (graceful_nonroot_positive hg R.root_bound hz hce (R.child_ne_root e he))
    (graceful_label_bound hg hce)
    (graceful_nonroot_positive hg R.root_bound hz hcd (R.child_ne_root d hd))
    (graceful_label_bound hg hcd) (by decide) (by decide) heq
  exact R.child_injective e d he hd (graceful_label_injective hg hce hcd ht.1)

theorem tripleFn_old_ne_near {v e : Nat} (hv : v ≤ k*l) (he : e < k*l) :
    TF (3*v) ≠ TF (tripleNearIndex R.child e) := by
  intro heq
  by_cases hvr : v = root
  · subst v
    have hb := tripleFn_near_bound hg R hz he
    rw [tripleFn_root R hz] at heq
    omega
  · have hc := R.child_bound he
    rw [tripleFn_old, tripleFn_near, (tripleOld_asLabel (k*l)), (tripleNear_asLabel (k*l))] at heq
    have ht := tripleLabel_injective
      (graceful_nonroot_positive hg R.root_bound hz hv hvr) (graceful_label_bound hg hv)
      (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
      (graceful_label_bound hg hc) (tripleOldSlot_bound _) (tripleNearSlot_bound _) heq
    have hvc := graceful_label_injective hg hv hc ht.1
    rw [hvc] at ht
    cases hb : R.even (R.child e) <;> simp [hb, tripleOldSlot, tripleNearSlot] at ht

theorem tripleFn_old_ne_mid {v e : Nat} (hv : v ≤ k*l) (he : e < k*l) :
    TF (3*v) ≠ TF (tripleMidIndex R.child e) := by
  intro heq
  by_cases hvr : v = root
  · subst v
    have hb := tripleFn_mid_bound hg R hz he
    rw [tripleFn_root R hz] at heq
    omega
  · have hc := R.child_bound he
    rw [tripleFn_old, tripleFn_mid, (tripleOld_asLabel (k*l)), tripleMiddle_asLabel] at heq
    have ht := tripleLabel_injective
      (graceful_nonroot_positive hg R.root_bound hz hv hvr) (graceful_label_bound hg hv)
      (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
      (graceful_label_bound hg hc) (tripleOldSlot_bound _) (by decide) heq
    cases hb : R.even v <;> simp [hb, tripleOldSlot] at ht

theorem tripleFn_near_ne_mid {e d : Nat} (he : e < k*l) (hd : d < k*l) :
    TF (tripleNearIndex R.child e) ≠ TF (tripleMidIndex R.child d) := by
  intro heq
  have hce := R.child_bound he
  have hcd := R.child_bound hd
  rw [tripleFn_near, tripleFn_mid, (tripleNear_asLabel (k*l)), tripleMiddle_asLabel] at heq
  have ht := tripleLabel_injective
    (graceful_nonroot_positive hg R.root_bound hz hce (R.child_ne_root e he))
    (graceful_label_bound hg hce)
    (graceful_nonroot_positive hg R.root_bound hz hcd (R.child_ne_root d hd))
    (graceful_label_bound hg hcd) (tripleNearSlot_bound _) (by decide) heq
  cases hb : R.even (R.child e) <;> simp [hb, tripleNearSlot] at ht

theorem tripleFn_bound {i : Nat} (hi : i ≤ 3*(k*l)) : TF i ≤ 3*(k*l) := by
  rcases triple_vertex_cases (k*l) R.child i hi with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · by_cases hvr : v = root
    · subst v
      rw [tripleFn_root R hz]
      omega
    · exact (tripleFn_old_bound hg R hz hv hvr).2
  · exact (tripleFn_near_bound hg R hz he).2
  · exact (tripleFn_mid_bound hg R hz he).2

theorem tripleFn_injective {i j : Nat} (hi : i ≤ 3*(k*l)) (hj : j ≤ 3*(k*l))
    (heq : TF i = TF j) : i = j := by
  rcases triple_vertex_cases (k*l) R.child i hi with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
    rcases triple_vertex_cases (k*l) R.child j hj with ⟨w, hw, rfl⟩ | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have := tripleFn_old_injective hg R hz hv hw heq
    omega
  · exact False.elim (tripleFn_old_ne_near hg R hz hv hd heq)
  · exact False.elim (tripleFn_old_ne_mid hg R hz hv hd heq)
  · exact False.elim (tripleFn_old_ne_near hg R hz hw he heq.symm)
  · have := tripleFn_near_injective hg R hz he hd heq
    subst d
    rfl
  · exact False.elim (tripleFn_near_ne_mid hg R hz he hd heq)
  · exact False.elim (tripleFn_old_ne_mid hg R hz hw he heq.symm)
  · exact False.elim (tripleFn_near_ne_mid hg R hz hd he heq.symm)
  · have := tripleFn_mid_injective hg R hz he hd heq
    subst d
    rfl

theorem tripleFn_surjective {x : Nat} (hx : x ≤ 3*(k*l)) :
    ∃ i, i ≤ 3*(k*l) ∧ TF i = x := by
  by_cases hx₀ : x = 0
  · refine ⟨3*root, by have := R.root_bound; omega, ?_⟩
    rw [hx₀, tripleFn_root R hz]
  · obtain ⟨t, ht₀, ht₁, slot, hs, htx⟩ := tripleLabel_surjective (by omega) hx
    obtain ⟨v, hv, hvt⟩ := graceful_label_coverage hg ht₁
    have hvr : v ≠ root := by intro h; subst v; omega
    obtain ⟨e, he, hce⟩ := R.child_surjective v hv hvr
    by_cases hmid : slot = 1
    · refine ⟨tripleMidIndex R.child e, tripleMidIndex_bound _ _ _ he, ?_⟩
      rw [tripleFn_mid, hce, hvt, tripleMiddle_asLabel, ← hmid, htx]
    · by_cases hold : slot = tripleOldSlot (R.even v)
      · refine ⟨3*v, by omega, ?_⟩
        rw [tripleFn_old, hvt, (tripleOld_asLabel (k*l)), ← hold, htx]
      · have hnear : slot = tripleNearSlot (R.even v) := by
          cases hb : R.even v <;> simp_all [tripleOldSlot, tripleNearSlot] <;> omega
        refine ⟨tripleNearIndex R.child e, tripleNearIndex_bound _ _ _ he, ?_⟩
        rw [tripleFn_near, hce, hvt, (tripleNear_asLabel (k*l)), ← hnear, htx]

end TripleLabels

theorem triple_parent_zero (l e : Nat) : parent (3*l) (3*e) = 3*parent l e := by
  unfold parent
  rw [Nat.mul_mod_mul_left]
  by_cases h : e % l = 0
  · simp [h]
  · have hthree : 3 * (e % l) ≠ 0 := by omega
    simp [h, hthree]

theorem triple_parent_inner (l e j : Nat) (hj₀ : 1 ≤ j) (hj₁ : j ≤ 2) :
    parent (3*l) (3*e+j) = 3*e+j := by
  have hm := Nat.mod_mul_right_mod (3*e+j) 3 l
  have hne : (3*e+j) % (3*l) ≠ 0 := by
    intro h
    rw [h] at hm
    simp only [Nat.zero_mod] at hm
    omega
  simp [parent, hne]

section TripleEdges

variable {k l root : Nat} {labels : List Nat}
variable (hg : Graceful k l labels) (R : Rooting k l root) (hz : labels.getD root 0 = 0)

local notation "TF" => tripleFn (k*l) (fun v => labels.getD v 0) R.child R.even
local notation "TD" => fnEdge (3*l) TF
local notation "OD" => edgeDiff l labels
local notation "I₁" => fun e => tripleInternal (k*l) (labels.getD (R.child e) 0) 1
local notation "I₂" => fun e => tripleInternal (k*l) (labels.getD (R.child e) 0) 2

theorem triple_edge_zero (e : Nat) :
    TD (3*e) = adiff
      (tripleOld (R.even (parent l e)) (labels.getD (parent l e) 0)) (TF (3*e+1)) := by
  rw [fnEdge, triple_parent_zero, tripleFn_old]

theorem triple_edge_one (e : Nat) : TD (3*e+1) = adiff (TF (3*e+1)) (TF (3*e+2)) := by
  have hi : 3*e+1+1 = 3*e+2 := by omega
  rw [fnEdge, triple_parent_inner l e 1 (by decide) (by decide), hi]

theorem triple_edge_two (e : Nat) :
    TD (3*e+2) = adiff (TF (3*e+2))
      (tripleOld (R.even (e+1)) (labels.getD (e+1) 0)) := by
  have hi : 3*e+2+1 = 3*(e+1) := by omega
  rw [fnEdge, triple_parent_inner l e 2 (by decide) (by decide), hi, tripleFn_old]

include hg hz in
theorem triple_positive_or_even {v : Nat} (hv : v ≤ k*l) :
    1 ≤ labels.getD v 0 ∨ R.even v = true := by
  by_cases hr : v = root
  · subst v
    exact Or.inr R.root_even
  · exact Or.inl (graceful_nonroot_positive hg R.root_bound hz hv hr)

include hg hz in
theorem triple_edge_outward {e : Nat} (he : e < k*l) (hc : R.child e = e+1) :
    TD (3*e) = 3*OD e ∧
      ((TD (3*e+1) = I₁ e ∧ TD (3*e+2) = I₂ e) ∨
       (TD (3*e+1) = I₂ e ∧ TD (3*e+2) = I₁ e)) := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ k*l := by omega
  have ht : 1 ≤ labels.getD (e+1) 0 := by
    simpa only [hc] using graceful_nonroot_positive hg R.root_bound hz
      (R.child_bound he) (R.child_ne_root e he)
  have htq := graceful_label_bound hg hv
  have hpar : (R.even (parent l e)).not = R.even (e+1) := by
    rw [R.opposite e he]
    simp
  have hfirst : TF (3*e+1) = tripleNear (R.even (e+1)) (labels.getD (e+1) 0) := by
    simpa [tripleNearIndex, hc] using
      tripleFn_near (k*l) (fun v => labels.getD v 0) R.child R.even e
  have hsecond : TF (3*e+2) = tripleMiddle (k*l) (labels.getD (e+1) 0) := by
    simpa [tripleMidIndex, hc] using
      tripleFn_mid (k*l) (fun v => labels.getD v 0) R.child R.even e
  constructor
  · rw [triple_edge_zero, hfirst, ← hpar]
    exact triple_connecting_difference ht (triple_positive_or_even hg R hz hp)
  · cases hpbool : R.even (e+1) with
    | false =>
      left
      constructor
      · rw [triple_edge_one, hfirst, hsecond, hpbool]
        simpa [tripleNear, hc] using triple_first_internal ht htq
      · rw [triple_edge_two, hsecond, hpbool]
        simpa [tripleOld, hc] using triple_second_internal ht htq
    | true =>
      right
      constructor
      · rw [triple_edge_one, hfirst, hsecond, hpbool, adiff_comm]
        simpa [tripleNear, hc] using triple_second_internal ht htq
      · rw [triple_edge_two, hsecond, hpbool, adiff_comm]
        simpa [tripleOld, hc] using triple_first_internal ht htq

include hg hz in
theorem triple_edge_inward {e : Nat} (he : e < k*l) (hc : R.child e = parent l e) :
    TD (3*e+2) = 3*OD e ∧
      ((TD (3*e) = I₁ e ∧ TD (3*e+1) = I₂ e) ∨
       (TD (3*e) = I₂ e ∧ TD (3*e+1) = I₁ e)) := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ k*l := by omega
  have ht : 1 ≤ labels.getD (parent l e) 0 := by
    simpa only [hc] using graceful_nonroot_positive hg R.root_bound hz
      (R.child_bound he) (R.child_ne_root e he)
  have htq := graceful_label_bound hg hp
  have hpne : parent l e ≠ e+1 := by have hple := parent_le l e; omega
  have hfirst : TF (3*e+1) = tripleMiddle (k*l) (labels.getD (parent l e) 0) := by
    simpa [tripleMidIndex, hc, hpne] using
      tripleFn_mid (k*l) (fun v => labels.getD v 0) R.child R.even e
  have hsecond : TF (3*e+2) = tripleNear (R.even (parent l e)) (labels.getD (parent l e) 0) := by
    simpa [tripleNearIndex, hc, hpne] using
      tripleFn_near (k*l) (fun v => labels.getD v 0) R.child R.even e
  constructor
  · rw [triple_edge_two, hsecond, adiff_comm, R.opposite e he]
    calc
      adiff (tripleOld (R.even (e+1)) (labels.getD (e+1) 0))
          (tripleNear (!(R.even (e+1))) (labels.getD (parent l e) 0)) =
          3*adiff (labels.getD (e+1) 0) (labels.getD (parent l e) 0) :=
        triple_connecting_difference ht (triple_positive_or_even hg R hz hv)
      _ = 3*OD e := by rw [adiff_comm]; rfl
  · cases hpbool : R.even (parent l e) with
    | false =>
      right
      constructor
      · rw [triple_edge_zero, hfirst, hpbool, adiff_comm]
        simpa [tripleOld, hc] using triple_second_internal ht htq
      · rw [triple_edge_one, hfirst, hsecond, hpbool, adiff_comm]
        simpa [tripleNear, hc] using triple_first_internal ht htq
    | true =>
      left
      constructor
      · rw [triple_edge_zero, hfirst, hpbool]
        simpa [tripleOld, hc] using triple_first_internal ht htq
      · rw [triple_edge_one, hfirst, hsecond, hpbool]
        simpa [tripleNear, hc] using triple_second_internal ht htq

include hg hz in
theorem triple_edge_block {e : Nat} (he : e < k*l) :
    (TD (3*e) = 3*OD e ∧ TD (3*e+1) = I₁ e ∧ TD (3*e+2) = I₂ e) ∨
    (TD (3*e) = 3*OD e ∧ TD (3*e+1) = I₂ e ∧ TD (3*e+2) = I₁ e) ∨
    (TD (3*e) = I₁ e ∧ TD (3*e+1) = I₂ e ∧ TD (3*e+2) = 3*OD e) ∨
    (TD (3*e) = I₂ e ∧ TD (3*e+1) = I₁ e ∧ TD (3*e+2) = 3*OD e) := by
  rcases R.child_endpoint e he with hc | hc
  · have hp := triple_edge_inward hg R hz he hc
    rcases hp.2 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2, hp.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2, hp.1⟩))
  · have hp := triple_edge_outward hg R hz he hc
    rcases hp.2 with h | h
    · exact Or.inl ⟨hp.1, h.1, h.2⟩
    · exact Or.inr (Or.inl ⟨hp.1, h.1, h.2⟩)

include hg hz in
theorem triple_internal_range {e slot : Nat} (he : e < k*l)
    (hs₀ : 1 ≤ slot) (hs₁ : slot ≤ 2) :
    1 ≤ tripleInternal (k*l) (labels.getD (R.child e) 0) slot ∧
      tripleInternal (k*l) (labels.getD (R.child e) 0) slot < 3*(k*l) ∧
      tripleInternal (k*l) (labels.getD (R.child e) 0) slot % 3 ≠ 0 := by
  exact tripleInternal_range
    (graceful_nonroot_positive hg R.root_bound hz (R.child_bound he) (R.child_ne_root e he))
    (graceful_label_bound hg (R.child_bound he)) hs₀ hs₁

include hg in
theorem triple_internal_injective {e d slot other : Nat} (he : e < k*l) (hd : d < k*l)
    (hs₀ : 1 ≤ slot) (hs₁ : slot ≤ 2) (ho₀ : 1 ≤ other) (ho₁ : other ≤ 2)
    (hval : tripleInternal (k*l) (labels.getD (R.child e) 0) slot =
      tripleInternal (k*l) (labels.getD (R.child d) 0) other) : e = d ∧ slot = other := by
  have ht := tripleInternal_injective hs₀ hs₁ ho₀ ho₁ hval
  exact ⟨R.child_injective e d he hd
    (graceful_label_injective hg (R.child_bound he) (R.child_bound hd) ht.1), ht.2⟩

include hg hz in
theorem triple_blocks_unique {e d x : Nat} (he : e < k*l) (hd : d < k*l)
    (hxe : x = 3*OD e ∨ x = I₁ e ∨ x = I₂ e)
    (hxd : x = 3*OD d ∨ x = I₁ d ∨ x = I₂ d) : e = d := by
  have he₁ := triple_internal_range hg R hz he (slot := 1) (by decide) (by decide)
  have he₂ := triple_internal_range hg R hz he (slot := 2) (by decide) (by decide)
  have hd₁ := triple_internal_range hg R hz hd (slot := 1) (by decide) (by decide)
  have hd₂ := triple_internal_range hg R hz hd (slot := 2) (by decide) (by decide)
  dsimp only at hxe hxd
  rcases hxe with hxe | hxe | hxe <;> rcases hxd with hxd | hxd | hxd
  · exact graceful_edge_injective hg he hd (by omega)
  · omega
  · omega
  · omega
  · exact (triple_internal_injective hg R he hd (by decide) (by decide)
      (by decide) (by decide) (hxe.symm.trans hxd)).1
  · exact (triple_internal_injective hg R he hd (by decide) (by decide)
      (by decide) (by decide) (hxe.symm.trans hxd)).1
  · omega
  · exact (triple_internal_injective hg R he hd (by decide) (by decide)
      (by decide) (by decide) (hxe.symm.trans hxd)).1
  · exact (triple_internal_injective hg R he hd (by decide) (by decide)
      (by decide) (by decide) (hxe.symm.trans hxd)).1

include hg hz in
theorem triple_edge_cases {i : Nat} (hi : i < 3*(k*l)) :
    ∃ e, e < k*l ∧ (i = 3*e ∨ i = 3*e+1 ∨ i = 3*e+2) ∧
      (TD i = 3*OD e ∨ TD i = I₁ e ∨ TD i = I₂ e) := by
  have he : i/3 < k*l := by omega
  have heq : i = 3*(i/3) ∨ i = 3*(i/3)+1 ∨ i = 3*(i/3)+2 := by omega
  refine ⟨i/3, he, heq, ?_⟩
  have hp := triple_edge_block hg R hz he
  rcases heq with hi | hi | hi <;> have hrewrite := congrArg TD hi <;>
    rcases hp with hp | hp | hp | hp <;> dsimp only at * <;> omega

include hg hz in
theorem triple_edges_bound {i : Nat} (hi : i < 3*(k*l)) :
    1 ≤ TD i ∧ TD i ≤ 3*(k*l) := by
  obtain ⟨e, he, _, hv⟩ := triple_edge_cases hg R hz hi
  have ho := graceful_edge_bound hg he
  have h₁ := triple_internal_range hg R hz he (slot := 1) (by decide) (by decide)
  have h₂ := triple_internal_range hg R hz he (slot := 2) (by decide) (by decide)
  rcases hv with hv | hv | hv <;> (try dsimp only at hv) <;> omega

include hg hz in
theorem triple_block_distinct {e : Nat} (he : e < k*l) :
    TD (3*e) ≠ TD (3*e+1) ∧ TD (3*e) ≠ TD (3*e+2) ∧
      TD (3*e+1) ≠ TD (3*e+2) := by
  have h₁ := triple_internal_range hg R hz he (slot := 1) (by decide) (by decide)
  have h₂ := triple_internal_range hg R hz he (slot := 2) (by decide) (by decide)
  have hi : I₁ e ≠ I₂ e := by
    intro heq
    have hs := tripleInternal_injective (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
      (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) heq
    omega
  rcases triple_edge_block hg R hz he with hp | hp | hp | hp <;>
    rw [hp.1, hp.2.1, hp.2.2] <;> dsimp only at * <;> omega

include hg hz in
theorem triple_edges_injective {i j : Nat} (hi : i < 3*(k*l)) (hj : j < 3*(k*l))
    (hij : TD i = TD j) : i = j := by
  obtain ⟨e, he, hie, hdi⟩ := triple_edge_cases hg R hz hi
  obtain ⟨d, hd, hjd, hdj⟩ := triple_edge_cases hg R hz hj
  have hed := triple_blocks_unique hg R hz he hd hdi (hij ▸ hdj)
  subst d
  have hn := triple_block_distinct hg R hz he
  rcases hie with hie | hie | hie <;> rcases hjd with hjd | hjd | hjd <;>
    rw [hie, hjd] at hij <;> omega

include hg hz in
theorem triple_edges_surjective {x : Nat} (hx : 1 ≤ x) (hxq : x ≤ 3*(k*l)) :
    ∃ i, i < 3*(k*l) ∧ TD i = x := by
  by_cases hm : x % 3 = 0
  · obtain ⟨e, he, hed⟩ := graceful_edges_coverage hg (d := x/3) (by omega) (by omega)
    have heq : 3*OD e = x := by omega
    rcases triple_edge_block hg R hz he with hp | hp | hp | hp
    · exact ⟨3*e, by omega, hp.1.trans heq⟩
    · exact ⟨3*e, by omega, hp.1.trans heq⟩
    · exact ⟨3*e+2, by omega, hp.2.2.trans heq⟩
    · exact ⟨3*e+2, by omega, hp.2.2.trans heq⟩
  · obtain ⟨t, ht, htq, slot, hs, hs₂, htd⟩ :=
      tripleInternal_surjective (q := k*l) hx (by omega) hm
    obtain ⟨v, hv, hvt⟩ := graceful_label_coverage hg htq
    have hvr : v ≠ root := by intro h; subst v; omega
    obtain ⟨e, he, hce⟩ := R.child_surjective v hv hvr
    have heq : I₁ e = x ∨ I₂ e = x := by
      dsimp only
      rw [hce, hvt]
      have hslot : slot = 1 ∨ slot = 2 := by omega
      rcases hslot with hslot | hslot
      · left
        simpa only [hslot] using htd
      · right
        simpa only [hslot] using htd
    rcases triple_edge_block hg R hz he with hp | hp | hp | hp <;> rcases heq with heq | heq
    · exact ⟨3*e+1, by omega, hp.2.1.trans heq⟩
    · exact ⟨3*e+2, by omega, hp.2.2.trans heq⟩
    · exact ⟨3*e+2, by omega, hp.2.2.trans heq⟩
    · exact ⟨3*e+1, by omega, hp.2.1.trans heq⟩
    · exact ⟨3*e, by omega, hp.1.trans heq⟩
    · exact ⟨3*e+1, by omega, hp.2.1.trans heq⟩
    · exact ⟨3*e+1, by omega, hp.2.1.trans heq⟩
    · exact ⟨3*e, by omega, hp.1.trans heq⟩

include hg hz in
theorem triple_graceful : Graceful k (3*l) (labelsFrom (3*(k*l)) TF) := by
  have hq : k*(3*l) = 3*(k*l) := by simp [Nat.mul_left_comm]
  rw [← hq]
  apply graceful_of_bijections k (3*l)
  · intro i hi
    have hb := tripleFn_bound hg R hz (i := i) (by omega)
    omega
  · intro i j hi hj heq
    exact tripleFn_injective hg R hz (by omega) (by omega) heq
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := tripleFn_surjective hg R hz (by omega : y ≤ 3*(k*l))
    exact ⟨i, by omega, hiy⟩
  · intro e he
    have hb := triple_edges_bound hg R hz (by omega : e < 3*(k*l))
    change 1 ≤ TD e ∧ TD e ≤ k*(3*l)
    omega
  · intro e d he hd heq
    exact triple_edges_injective hg R hz (by omega) (by omega) heq
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := triple_edges_surjective hg R hz hy (by omega : y ≤ 3*(k*l))
    exact ⟨e, by omega, hey⟩

include hg hz in
theorem tripleFn_near_maximum {e : Nat} (he : e < k*l) (hm : OD e = k*l)
    (hroot : root = parent l e ∨ root = e+1) :
    TF (tripleNearIndex R.child e) = 3*(k*l) := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ k*l := by omega
  have hpos := graceful_nonroot_positive hg R.root_bound hz
    (R.child_bound he) (R.child_ne_root e he)
  have hend := max_edge_endpoints (graceful_label_bound hg hp)
    (graceful_label_bound hg hv) hm
  have hlabel : labels.getD (R.child e) 0 = k*l := by
    rcases R.child_endpoint e he with hc | hc <;> rw [hc] at hpos ⊢ <;>
      rcases hend with hend | hend <;> omega
  have hcolor : R.even (R.child e) = false := by
    rcases hroot with hroot | hroot
    · have hc : R.child e = e+1 := by
        rcases R.child_endpoint e he with hc | hc
        · exact False.elim ((R.child_ne_root e he) (hc.trans hroot.symm))
        · exact hc
      have hparent : R.even (parent l e) = true := by rw [← hroot]; exact R.root_even
      have hpar := R.opposite e he
      rw [hparent] at hpar
      rw [hc]
      cases hb : R.even (e+1) with
      | false => rfl
      | true => simp [hb] at hpar
    · have hc : R.child e = parent l e := by
        rcases R.child_endpoint e he with hc | hc
        · exact hc
        · exact False.elim ((R.child_ne_root e he) (hc.trans hroot.symm))
      rw [hc, R.opposite e he, ← hroot, R.root_even]
      rfl
  rw [tripleFn_near, hcolor, hlabel]
  simp [tripleNear]

include hg hz in
theorem triple_near_zero {e : Nat} (he : e < k*l) (hm : OD e = k*l)
    (hroot : root = parent l e ∨ root = e+1) :
    ZeroAt k (3*l) (tripleNearIndex R.child e) := by
  have hbound := tripleNearIndex_bound (k*l) R.child e he
  have hq : k*(3*l) = 3*(k*l) := by simp [Nat.mul_left_comm]
  apply zeroAt_of_zero_or_max (triple_graceful hg R hz) (by omega)
  right
  rw [labelsFrom_getD _ hbound, tripleFn_near_maximum hg R hz he hm hroot]
  exact hq.symm

end TripleEdges

theorem triple_zero_preserved {k l root : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (hr : root ≤ k*l)
    (hz : labels.getD root 0 = 0) : ZeroAt k (3*l) (3*root) := by
  let R := spiderRooting k l root hl hr
  let f := tripleFn (k*l) (fun v => labels.getD v 0) R.child R.even
  refine ⟨labelsFrom (3*(k*l)) f, triple_graceful hg R hz, ?_⟩
  rw [labelsFrom_getD f (by omega)]
  exact tripleFn_root R hz

theorem triple_zero_inner {k l e : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (he : e < k*l)
    (hm : edgeDiff l labels e = k*l) (hz : labels.getD (parent l e) 0 = 0) :
    ZeroAt k (3*l) (3*e+1) := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  let R := spiderRooting k l (parent l e) hl hp
  have hc : R.child e = e+1 := by
    rcases R.child_endpoint e he with hc | hc
    · exact False.elim ((R.child_ne_root e he) hc)
    · exact hc
  have hzero := triple_near_zero hg R hz he hm (Or.inl rfl)
  simpa only [tripleNearIndex, hc, if_true] using hzero

theorem triple_zero_outer {k l e : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (he : e < k*l)
    (hm : edgeDiff l labels e = k*l) (hz : labels.getD (e+1) 0 = 0) :
    ZeroAt k (3*l) (3*e+2) := by
  have hp : e+1 ≤ k*l := by omega
  let R := spiderRooting k l (e+1) hl hp
  have hc : R.child e ≠ e+1 := R.child_ne_root e he
  have hzero := triple_near_zero hg R hz he hm (Or.inr rfl)
  simpa only [tripleNearIndex, if_neg hc] using hzero

/-- A single final tripling converts the actual maximum-edge property into
zero-rotatability at every old and new vertex of the numbered spider. -/
theorem strong_triple {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (hs : StronglyGraceful k l) : ZeroRotatable k (3*l) := by
  intro i hi
  have hq : k*(3*l) = 3*(k*l) := by simp [Nat.mul_left_comm]
  by_cases hmod : i % 3 = 0
  · obtain ⟨labels, hg, hz⟩ := strong_implies_zero hk hl hs (i/3) (by omega)
    have hi' : i = 3*(i/3) := by omega
    rw [hi']
    exact triple_zero_preserved hg hl (by omega) hz
  · have he : i/3 < k*l := by omega
    obtain ⟨labels, hg, hm⟩ := hs (i/3) he
    by_cases hrem : i % 3 = 1
    · obtain ⟨labs, hlg, hlm, hlz⟩ :=
        maximum_zero_endpoint hg he hm (v := parent l (i/3)) (Or.inl rfl)
      have hi' : i = 3*(i/3)+1 := by omega
      rw [hi']
      exact triple_zero_inner hlg hl he hlm hlz
    · obtain ⟨labs, hlg, hlm, hlz⟩ :=
        maximum_zero_endpoint hg he hm (v := i/3+1) (Or.inr rfl)
      have hi' : i = 3*(i/3)+2 := by omega
      rw [hi']
      exact triple_zero_outer hlg hl he hlm hlz

end Spider.Subdivision
