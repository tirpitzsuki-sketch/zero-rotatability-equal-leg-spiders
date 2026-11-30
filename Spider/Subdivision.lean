import Spider.FiniteBijection
import Spider.Rooting

/-!
# Twofold subdivision and threefold arithmetic partitions

The twofold construction below is proved for the actual numbered spider,
including its complete vertex and edge permutations.  The threefold
arithmetic is used by the separate `TripleSubdivision` module.
-/

namespace Spider.Subdivision

def doubleLabel (q t : Nat) (side : Bool) : Nat :=
  if side then 2*q+1-2*t else 2*t

theorem doubleLabel_bound {q t : Nat} {side : Bool} (ht : 1 ≤ t) (htq : t ≤ q) :
    1 ≤ doubleLabel q t side ∧ doubleLabel q t side ≤ 2*q := by
  cases side <;> simp only [doubleLabel, Bool.false_eq_true, if_false, if_true] <;> omega

theorem doubleLabel_injective {q t u : Nat} {side other : Bool}
    (_ht : 1 ≤ t) (htq : t ≤ q) (_hu : 1 ≤ u) (huq : u ≤ q)
    (he : doubleLabel q t side = doubleLabel q u other) : t = u ∧ side = other := by
  cases side <;> cases other <;> simp_all [doubleLabel] <;> omega

theorem doubleLabel_surjective {q x : Nat} (hx : 1 ≤ x) (hxq : x ≤ 2*q) :
    ∃ t, 1 ≤ t ∧ t ≤ q ∧ ∃ side, doubleLabel q t side = x := by
  by_cases he : x % 2 = 0
  · refine ⟨x/2, by omega, by omega, false, ?_⟩
    simp only [doubleLabel, Bool.false_eq_true, if_false]
    omega
  · refine ⟨q-x/2, by omega, by omega, true, ?_⟩
    simp only [doubleLabel, if_true]
    omega

def doublePacked (q i : Nat) : Nat :=
  if i < q then 2*(i+1) else 2*q+1-2*(i-q+1)

theorem doublePacked_perm (q : Nat) :
    ((List.range (2*q)).map (doublePacked q)).Perm (List.range' 1 (2*q)) := by
  apply map_range_perm_range'
  · intro i hi
    unfold doublePacked
    split <;> omega
  · intro i hi j hj he
    unfold doublePacked at he
    split at he <;> split at he <;> omega
  · intro x hx hxq
    by_cases he : x % 2 = 0
    · refine ⟨x/2-1, by omega, ?_⟩
      unfold doublePacked
      split <;> omega
    · refine ⟨q+(q-x/2-1), by omega, ?_⟩
      unfold doublePacked
      split <;> omega

def doubleOdd (q t : Nat) : Nat := adiff (4*t) (2*q+1)

theorem doubleOdd_range {q t : Nat} (ht : 1 ≤ t) (htq : t ≤ q) :
    1 ≤ doubleOdd q t ∧ doubleOdd q t < 2*q ∧ doubleOdd q t % 2 = 1 := by
  unfold doubleOdd adiff
  omega

theorem doubleOdd_injective {q t u : Nat}
    (he : doubleOdd q t = doubleOdd q u) : t = u := by
  unfold doubleOdd adiff at he
  omega

theorem doubleOdd_surjective {q d : Nat} (hd : 1 ≤ d) (hdq : d < 2*q)
    (ho : d % 2 = 1) : ∃ t, 1 ≤ t ∧ t ≤ q ∧ doubleOdd q t = d := by
  by_cases hq : q % 2 = 0
  · by_cases hdm : d % 4 = 1
    · refine ⟨(2*q+1-d)/4, by omega, by omega, ?_⟩
      unfold doubleOdd adiff
      omega
    · refine ⟨(2*q+1+d)/4, by omega, by omega, ?_⟩
      unfold doubleOdd adiff
      omega
  · by_cases hdm : d % 4 = 1
    · refine ⟨(2*q+1+d)/4, by omega, by omega, ?_⟩
      unfold doubleOdd adiff
      omega
    · refine ⟨(2*q+1-d)/4, by omega, by omega, ?_⟩
      unfold doubleOdd adiff
      omega

def doubleOld (q : Nat) (even : Bool) (t : Nat) : Nat :=
  if even then 2*t else 2*q+1-2*t

def doubleMiddle (q : Nat) (even : Bool) (t : Nat) : Nat :=
  2*q+1-doubleOld q even t

theorem double_connecting_difference {q p t : Nat} {parentEven : Bool}
    (hpq : p ≤ q) (htq : t ≤ q) :
    adiff (doubleOld q parentEven p) (doubleMiddle q (!parentEven) t) =
      2*adiff p t := by
  cases parentEven <;>
    simp only [doubleOld, doubleMiddle, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, adiff] <;> omega

theorem double_internal_difference {q t : Nat} {even : Bool} (htq : t ≤ q) :
    adiff (doubleMiddle q even t) (doubleOld q even t) = doubleOdd q t := by
  cases even <;>
    simp only [doubleOld, doubleMiddle, doubleOdd, Bool.false_eq_true,
      if_false, if_true, adiff] <;> omega

theorem double_maximum_segment (q : Nat) :
    doubleOld q true 0 = 0 ∧ doubleMiddle q false q = 2*q ∧
      doubleOld q false q = 1 := by
  simp [doubleOld, doubleMiddle] <;> omega

def tripleLabel (q t slot : Nat) : Nat :=
  if slot = 0 then 3*t else if slot = 1 then 3*q+1-3*t else 3*t-1

theorem tripleLabel_bound {q t slot : Nat} (ht : 1 ≤ t) (htq : t ≤ q)
    (_hs : slot ≤ 2) :
    1 ≤ tripleLabel q t slot ∧ tripleLabel q t slot ≤ 3*q := by
  unfold tripleLabel
  split <;> (try split) <;> omega

theorem tripleLabel_injective {q t u slot other : Nat}
    (ht : 1 ≤ t) (htq : t ≤ q) (hu : 1 ≤ u) (huq : u ≤ q)
    (hs : slot ≤ 2) (ho : other ≤ 2)
    (he : tripleLabel q t slot = tripleLabel q u other) : t = u ∧ slot = other := by
  unfold tripleLabel at he
  split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> omega

theorem tripleLabel_surjective {q x : Nat} (hx : 1 ≤ x) (hxq : x ≤ 3*q) :
    ∃ t, 1 ≤ t ∧ t ≤ q ∧ ∃ slot, slot ≤ 2 ∧ tripleLabel q t slot = x := by
  by_cases h0 : x % 3 = 0
  · refine ⟨x/3, by omega, by omega, 0, by omega, ?_⟩
    simp only [tripleLabel, if_true]
    omega
  · by_cases h1 : x % 3 = 1
    · refine ⟨q-x/3, by omega, by omega, 1, by omega, ?_⟩
      simp only [tripleLabel, Nat.one_ne_zero, if_false, if_true]
      omega
    · refine ⟨x/3+1, by omega, by omega, 2, by omega, ?_⟩
      simp only [tripleLabel, Nat.reduceEqDiff, if_false]
      omega

def triplePacked (q i : Nat) : Nat :=
  if i < q then 3*(i+1)
  else if i < 2*q then 3*q+1-3*(i-q+1)
  else 3*(i-2*q+1)-1

theorem triplePacked_perm (q : Nat) :
    ((List.range (3*q)).map (triplePacked q)).Perm (List.range' 1 (3*q)) := by
  apply map_range_perm_range'
  · intro i hi
    unfold triplePacked
    split <;> (try split) <;> omega
  · intro i hi j hj he
    unfold triplePacked at he
    split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> omega
  · intro x hx hxq
    by_cases h0 : x % 3 = 0
    · refine ⟨x/3-1, by omega, ?_⟩
      unfold triplePacked
      split <;> (try split) <;> omega
    · by_cases h1 : x % 3 = 1
      · refine ⟨q+(q-x/3-1), by omega, ?_⟩
        unfold triplePacked
        split <;> (try split) <;> omega
      · refine ⟨2*q+x/3, by omega, ?_⟩
        unfold triplePacked
        split <;> (try split) <;> omega

def tripleInternal (q t slot : Nat) : Nat := adiff (6*t) (3*q+slot)

theorem tripleInternal_range {q t slot : Nat}
    (ht : 1 ≤ t) (htq : t ≤ q) (hs : 1 ≤ slot) (hs2 : slot ≤ 2) :
    1 ≤ tripleInternal q t slot ∧ tripleInternal q t slot < 3*q ∧
      tripleInternal q t slot % 3 ≠ 0 := by
  unfold tripleInternal adiff
  omega

theorem tripleInternal_injective {q t u slot other : Nat}
    (hs : 1 ≤ slot) (hs2 : slot ≤ 2) (ho : 1 ≤ other) (ho2 : other ≤ 2)
    (he : tripleInternal q t slot = tripleInternal q u other) : t = u ∧ slot = other := by
  unfold tripleInternal adiff at he
  omega

theorem tripleInternal_surjective {q d : Nat} (hd : 1 ≤ d) (hdq : d < 3*q)
    (hn : d % 3 ≠ 0) :
    ∃ t, 1 ≤ t ∧ t ≤ q ∧ ∃ slot, 1 ≤ slot ∧ slot ≤ 2 ∧ tripleInternal q t slot = d := by
  by_cases hq : q % 2 = 0
  · by_cases h1 : d % 6 = 1
    · refine ⟨(3*q+1-d)/6, by omega, by omega, 1, by omega, by omega, ?_⟩
      unfold tripleInternal adiff
      omega
    · by_cases h2 : d % 6 = 2
      · refine ⟨(3*q+2-d)/6, by omega, by omega, 2, by omega, by omega, ?_⟩
        unfold tripleInternal adiff
        omega
      · by_cases h4 : d % 6 = 4
        · refine ⟨(3*q+2+d)/6, by omega, by omega, 2, by omega, by omega, ?_⟩
          unfold tripleInternal adiff
          omega
        · refine ⟨(3*q+1+d)/6, by omega, by omega, 1, by omega, by omega, ?_⟩
          unfold tripleInternal adiff
          omega
  · by_cases h1 : d % 6 = 1
    · refine ⟨(3*q+2+d)/6, by omega, by omega, 2, by omega, by omega, ?_⟩
      unfold tripleInternal adiff
      omega
    · by_cases h2 : d % 6 = 2
      · refine ⟨(3*q+1+d)/6, by omega, by omega, 1, by omega, by omega, ?_⟩
        unfold tripleInternal adiff
        omega
      · by_cases h4 : d % 6 = 4
        · refine ⟨(3*q+1-d)/6, by omega, by omega, 1, by omega, by omega, ?_⟩
          unfold tripleInternal adiff
          omega
        · refine ⟨(3*q+2-d)/6, by omega, by omega, 2, by omega, by omega, ?_⟩
          unfold tripleInternal adiff
          omega

def tripleOld (even : Bool) (t : Nat) : Nat := if even then 3*t else 3*t-1
def tripleNear (even : Bool) (t : Nat) : Nat := if even then 3*t-1 else 3*t
def tripleMiddle (q t : Nat) : Nat := 3*q+1-3*t

theorem triple_connecting_difference {p t : Nat} {parentEven : Bool}
    (ht : 1 ≤ t) (hp : 1 ≤ p ∨ parentEven = true) :
    adiff (tripleOld parentEven p) (tripleNear (!parentEven) t) = 3*adiff p t := by
  cases parentEven <;> simp_all [tripleOld, tripleNear, adiff] <;> omega

theorem triple_first_internal {q t : Nat} (_ht : 1 ≤ t) (htq : t ≤ q) :
    adiff (3*t) (tripleMiddle q t) = tripleInternal q t 1 := by
  unfold tripleMiddle tripleInternal adiff
  omega

theorem triple_second_internal {q t : Nat} (ht : 1 ≤ t) (htq : t ≤ q) :
    adiff (tripleMiddle q t) (3*t-1) = tripleInternal q t 2 := by
  unfold tripleMiddle tripleInternal adiff
  omega

theorem triple_maximum_segment (q : Nat) :
    tripleOld true 0 = 0 ∧ tripleNear false q = 3*q ∧
      tripleMiddle q q = 1 ∧ tripleOld false q = 3*q-1 := by
  simp [tripleOld, tripleNear, tripleMiddle]

theorem triple_complement_zero (q : Nat) : 3*q-tripleNear false q = 0 := by
  simp [tripleNear]

theorem nodup_getD_injective {xs : List Nat} (hn : xs.Nodup) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (he : xs.getD i 0 = xs.getD j 0) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hm := getD_mem (xs := xs) (i := j) (by simp at hj; omega) 0
        simp only [List.getD_cons_zero, List.getD_cons_succ] at he
        exact False.elim (hnd.1 (he ▸ hm))
    | succ i =>
      cases j with
      | zero =>
        have hm := getD_mem (xs := xs) (i := i) (by simp at hi; omega) 0
        simp only [List.getD_cons_zero, List.getD_cons_succ] at he
        exact False.elim (hnd.1 (he ▸ hm))
      | succ j =>
        apply congrArg Nat.succ
        apply ih hnd.2 (by simp at hi; omega) (by simp at hj; omega)
        simpa only [List.getD_cons_succ] using he

theorem graceful_label_injective {k l : Nat} {labels : List Nat}
    (hg : Graceful k l labels) {i j : Nat} (hi : i ≤ k*l) (hj : j ≤ k*l)
    (he : labels.getD i 0 = labels.getD j 0) : i = j := by
  exact nodup_getD_injective (hg.1.symm.nodup List.nodup_range)
    (by rw [graceful_length hg]; omega) (by rw [graceful_length hg]; omega) he

theorem graceful_edge_bound {k l e : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (he : e < k*l) :
    1 ≤ edgeDiff l labels e ∧ edgeDiff l labels e ≤ k*l := by
  have hm : edgeDiff l labels e ∈ edgeDiffs k l labels :=
    List.mem_map.mpr ⟨e, List.mem_range.mpr he, rfl⟩
  have hr := List.mem_range'_1.mp (hg.2.mem_iff.mp hm)
  omega

theorem graceful_edge_injective {k l e d : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (he : e < k*l) (hd : d < k*l)
    (heq : edgeDiff l labels e = edgeDiff l labels d) : e = d := by
  apply nodup_getD_injective (hg.2.symm.nodup List.nodup_range')
    (by simpa [edgeDiffs] using he) (by simpa [edgeDiffs] using hd)
  simpa [edgeDiffs, he, hd] using heq

theorem graceful_nonroot_positive {k l root v : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hr : root ≤ k*l) (hz : labels.getD root 0 = 0)
    (hv : v ≤ k*l) (hne : v ≠ root) : 1 ≤ labels.getD v 0 := by
  by_cases hzero : labels.getD v 0 = 0
  · have hi := graceful_label_injective hg hv hr (hzero.trans hz.symm)
    exact False.elim (hne hi)
  · omega

theorem doubleOld_asLabel (q t : Nat) (even : Bool) :
    doubleOld q even t = doubleLabel q t (!even) := by
  cases even <;> simp [doubleOld, doubleLabel]

theorem doubleMiddle_asLabel {q t : Nat} (even : Bool) (htq : t ≤ q) :
    doubleMiddle q even t = doubleLabel q t even := by
  cases even <;> simp [doubleMiddle, doubleOld, doubleLabel] <;> omega

def doubleFn (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (i : Nat) : Nat :=
  if i % 2 = 0 then doubleOld q (even (i/2)) (f (i/2))
  else doubleMiddle q (even (child (i/2))) (f (child (i/2)))

theorem doubleFn_even (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (v : Nat) :
    doubleFn q f child even (2*v) = doubleOld q (even v) (f v) := by
  simp [doubleFn, Nat.mul_comm]

theorem doubleFn_odd (q : Nat) (f child : Nat → Nat) (even : Nat → Bool) (e : Nat) :
    doubleFn q f child even (2*e+1) = doubleMiddle q (even (child e)) (f (child e)) := by
  have hd : (2*e+1)/2 = e := by omega
  simp [doubleFn, hd]

section DoubleLabels

variable {k l root : Nat} {labels : List Nat}
variable (hg : Graceful k l labels) (R : Rooting k l root) (hz : labels.getD root 0 = 0)

local notation "DF" => doubleFn (k*l) (fun v => labels.getD v 0) R.child R.even

include hz in

theorem doubleFn_root : DF (2*root) = 0 := by
  rw [doubleFn_even, R.root_even, hz]
  simp [doubleOld]

include hg hz

theorem doubleFn_old_bound {v : Nat} (hv : v ≤ k*l) (hne : v ≠ root) :
    1 ≤ DF (2*v) ∧ DF (2*v) ≤ 2*(k*l) := by
  rw [doubleFn_even, doubleOld_asLabel]
  exact doubleLabel_bound (graceful_nonroot_positive hg R.root_bound hz hv hne)
    (graceful_label_bound hg hv)

theorem doubleFn_mid_bound {e : Nat} (he : e < k*l) :
    1 ≤ DF (2*e+1) ∧ DF (2*e+1) ≤ 2*(k*l) := by
  have hc := R.child_bound he
  rw [doubleFn_odd, doubleMiddle_asLabel _ (graceful_label_bound hg hc)]
  exact doubleLabel_bound
    (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
    (graceful_label_bound hg hc)

theorem doubleFn_old_injective {v w : Nat} (hv : v ≤ k*l) (hw : w ≤ k*l)
    (he : DF (2*v) = DF (2*w)) : v = w := by
  by_cases hvr : v = root
  · subst v
    by_cases hwr : w = root
    · exact hwr.symm
    · have hb := doubleFn_old_bound hg R hz hw hwr
      rw [doubleFn_root R hz] at he
      omega
  · by_cases hwr : w = root
    · subst w
      have hb := doubleFn_old_bound hg R hz hv hvr
      rw [doubleFn_root R hz] at he
      omega
    · rw [doubleFn_even, doubleFn_even, doubleOld_asLabel, doubleOld_asLabel] at he
      have ht := doubleLabel_injective
        (graceful_nonroot_positive hg R.root_bound hz hv hvr) (graceful_label_bound hg hv)
        (graceful_nonroot_positive hg R.root_bound hz hw hwr) (graceful_label_bound hg hw) he
      exact graceful_label_injective hg hv hw ht.1

theorem doubleFn_mid_injective {e d : Nat} (he : e < k*l) (hd : d < k*l)
    (heq : DF (2*e+1) = DF (2*d+1)) : e = d := by
  have hce := R.child_bound he
  have hcd := R.child_bound hd
  rw [doubleFn_odd, doubleFn_odd,
      doubleMiddle_asLabel _ (graceful_label_bound hg hce),
      doubleMiddle_asLabel _ (graceful_label_bound hg hcd)] at heq
  have ht := doubleLabel_injective
    (graceful_nonroot_positive hg R.root_bound hz hce (R.child_ne_root e he))
    (graceful_label_bound hg hce)
    (graceful_nonroot_positive hg R.root_bound hz hcd (R.child_ne_root d hd))
    (graceful_label_bound hg hcd) heq
  exact R.child_injective e d he hd (graceful_label_injective hg hce hcd ht.1)

theorem doubleFn_old_ne_mid {v e : Nat} (hv : v ≤ k*l) (he : e < k*l) :
    DF (2*v) ≠ DF (2*e+1) := by
  intro heq
  by_cases hvr : v = root
  · subst v
    have hb := doubleFn_mid_bound hg R hz he
    rw [doubleFn_root R hz] at heq
    omega
  · have hc := R.child_bound he
    rw [doubleFn_even, doubleFn_odd, doubleOld_asLabel,
        doubleMiddle_asLabel _ (graceful_label_bound hg hc)] at heq
    have ht := doubleLabel_injective
      (graceful_nonroot_positive hg R.root_bound hz hv hvr) (graceful_label_bound hg hv)
      (graceful_nonroot_positive hg R.root_bound hz hc (R.child_ne_root e he))
      (graceful_label_bound hg hc) heq
    have hvc := graceful_label_injective hg hv hc ht.1
    rw [hvc] at ht
    cases R.even (R.child e) <;> simp at ht

theorem doubleFn_bound {i : Nat} (hi : i ≤ 2*(k*l)) : DF i ≤ 2*(k*l) := by
  by_cases hmod : i % 2 = 0
  · have heq : i = 2*(i/2) := by omega
    rw [heq]
    by_cases hr : i/2 = root
    · rw [hr, doubleFn_root R hz]
      omega
    · exact (doubleFn_old_bound hg R hz (by omega) hr).2
  · have heq : i = 2*(i/2)+1 := by omega
    rw [heq]
    exact (doubleFn_mid_bound hg R hz (by omega)).2

theorem doubleFn_injective {i j : Nat} (hi : i ≤ 2*(k*l)) (hj : j ≤ 2*(k*l))
    (heq : DF i = DF j) : i = j := by
  by_cases hm : i % 2 = 0 <;> by_cases hn : j % 2 = 0
  · have hei : i = 2*(i/2) := by omega
    have hej : j = 2*(j/2) := by omega
    rw [hei, hej] at heq
    have ht := doubleFn_old_injective hg R hz (by omega) (by omega) heq
    omega
  · have hei : i = 2*(i/2) := by omega
    have hej : j = 2*(j/2)+1 := by omega
    rw [hei, hej] at heq
    exact False.elim (doubleFn_old_ne_mid hg R hz (by omega) (by omega) heq)
  · have hei : i = 2*(i/2)+1 := by omega
    have hej : j = 2*(j/2) := by omega
    rw [hei, hej] at heq
    exact False.elim (doubleFn_old_ne_mid hg R hz (by omega) (by omega) heq.symm)
  · have hei : i = 2*(i/2)+1 := by omega
    have hej : j = 2*(j/2)+1 := by omega
    rw [hei, hej] at heq
    have ht := doubleFn_mid_injective hg R hz (by omega) (by omega) heq
    omega

theorem doubleFn_surjective {x : Nat} (hx : x ≤ 2*(k*l)) :
    ∃ i, i ≤ 2*(k*l) ∧ DF i = x := by
  by_cases hx0 : x = 0
  · refine ⟨2*root, by have := R.root_bound; omega, ?_⟩
    rw [hx0, doubleFn_root R hz]
  · obtain ⟨t, ht1, htq, side, htx⟩ := doubleLabel_surjective (by omega) hx
    obtain ⟨v, hv, hvt⟩ := graceful_label_coverage hg htq
    have hvr : v ≠ root := by intro he; subst v; omega
    obtain ⟨e, he, hce⟩ := R.child_surjective v hv hvr
    by_cases hs : side = R.even v
    · refine ⟨2*e+1, by omega, ?_⟩
      rw [doubleFn_odd, hce, hvt, doubleMiddle_asLabel _ htq, ← hs, htx]
    · have hs' : side = !(R.even v) := by cases side <;> cases hvb : R.even v <;> simp_all
      refine ⟨2*v, by omega, ?_⟩
      rw [doubleFn_even, hvt, doubleOld_asLabel, ← hs', htx]

end DoubleLabels

theorem double_parent_even (l e : Nat) : parent (2*l) (2*e) = 2*parent l e := by
  unfold parent
  rw [Nat.mul_mod_mul_left]
  by_cases hz : e % l = 0
  · simp [hz]
  · have hn : 2*(e % l) ≠ 0 := by omega
    simp [hz, hn]

theorem double_parent_odd {l : Nat} (hl : 0 < l) (e : Nat) :
    parent (2*l) (2*e+1) = 2*e+1 := by
  have hr := Nat.mod_lt e hl
  have hs : 2*(e%l)+1 < 2*l := by omega
  have h1 : 1 % (2*l) = 1 := Nat.mod_eq_of_lt (by omega)
  have hm : (2*e+1) % (2*l) = 2*(e%l)+1 := by
    rw [Nat.add_mod, Nat.mul_mod_mul_left, h1, Nat.mod_eq_of_lt hs]
  have hn : (2*e+1) % (2*l) ≠ 0 := by rw [hm]; omega
  simp [parent, hn]

def fnEdge (l : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  adiff (f (parent l e)) (f (e+1))

section DoubleEdges

variable {k l root : Nat} {labels : List Nat}
variable (hg : Graceful k l labels) (R : Rooting k l root) (hz : labels.getD root 0 = 0)
variable (hl : 0 < l)

local notation "DF" => doubleFn (k*l) (fun v => labels.getD v 0) R.child R.even
local notation "DD" => fnEdge (2*l) DF
local notation "OD" => edgeDiff l labels
local notation "IO" => (fun e => doubleOdd (k*l) (labels.getD (R.child e) 0))

theorem double_edge_even (e : Nat) :
    DD (2*e) = adiff
      (doubleOld (k*l) (R.even (parent l e)) (labels.getD (parent l e) 0))
      (doubleMiddle (k*l) (R.even (R.child e)) (labels.getD (R.child e) 0)) := by
  rw [fnEdge, double_parent_even, doubleFn_even, doubleFn_odd]

include hl in
theorem double_edge_odd (e : Nat) :
    DD (2*e+1) = adiff
      (doubleMiddle (k*l) (R.even (R.child e)) (labels.getD (R.child e) 0))
      (doubleOld (k*l) (R.even (e+1)) (labels.getD (e+1) 0)) := by
  have hi : 2*e+1+1 = 2*(e+1) := by omega
  rw [fnEdge, double_parent_odd hl, hi, doubleFn_odd, doubleFn_even]

include hg hl in
theorem double_edge_pair_outward {e : Nat} (he : e < k*l) (hchild : R.child e = e+1) :
    DD (2*e) = 2*OD e ∧ DD (2*e+1) = IO e := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ k*l := by omega
  have hpar : (R.even (parent l e)).not = R.even (e+1) := by
    rw [R.opposite e he]
    simp
  constructor
  · rw [double_edge_even, hchild, ← hpar]
    exact double_connecting_difference (graceful_label_bound hg hp) (graceful_label_bound hg hv)
  · rw [double_edge_odd R hl, hchild]
    simpa only [hchild] using
      (double_internal_difference (even := R.even (e+1)) (graceful_label_bound hg hv))

include hg hl in
theorem double_edge_pair_inward {e : Nat} (he : e < k*l)
    (hchild : R.child e = parent l e) :
    DD (2*e) = IO e ∧ DD (2*e+1) = 2*OD e := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ k*l := by omega
  constructor
  · rw [double_edge_even, hchild, adiff_comm]
    simpa only [hchild] using
      (double_internal_difference (even := R.even (parent l e)) (graceful_label_bound hg hp))
  · rw [double_edge_odd R hl, hchild, adiff_comm, R.opposite e he]
    calc
      adiff (doubleOld (k*l) (R.even (e+1)) (labels.getD (e+1) 0))
          (doubleMiddle (k*l) (!(R.even (e+1))) (labels.getD (parent l e) 0)) =
          2*adiff (labels.getD (e+1) 0) (labels.getD (parent l e) 0) :=
        double_connecting_difference (graceful_label_bound hg hv) (graceful_label_bound hg hp)
      _ = 2*OD e := by rw [adiff_comm]; rfl

include hg hl in
theorem double_edge_pair {e : Nat} (he : e < k*l) :
    (DD (2*e) = 2*OD e ∧ DD (2*e+1) = IO e) ∨
      (DD (2*e) = IO e ∧ DD (2*e+1) = 2*OD e) := by
  rcases R.child_endpoint e he with hc | hc
  · exact Or.inr (double_edge_pair_inward hg R hl he hc)
  · exact Or.inl (double_edge_pair_outward hg R hl he hc)

include hg hz in
theorem double_odd_range {e : Nat} (he : e < k*l) :
    1 ≤ IO e ∧ IO e < 2*(k*l) ∧ IO e % 2 = 1 := by
  exact doubleOdd_range
    (graceful_nonroot_positive hg R.root_bound hz (R.child_bound he) (R.child_ne_root e he))
    (graceful_label_bound hg (R.child_bound he))

include hg in
theorem double_odd_injective {e d : Nat} (he : e < k*l) (hd : d < k*l)
    (heq : IO e = IO d) : e = d := by
  have ht := doubleOdd_injective heq
  exact R.child_injective e d he hd
    (graceful_label_injective hg (R.child_bound he) (R.child_bound hd) ht)

include hg hz in
theorem double_blocks_unique {e d x : Nat} (he : e < k*l) (hd : d < k*l)
    (heq : x = 2*OD e ∨ x = IO e) (hdq : x = 2*OD d ∨ x = IO d) : e = d := by
  rcases heq with heq | heq <;> rcases hdq with hdq | hdq
  · exact graceful_edge_injective hg he hd (by omega)
  · have ho := double_odd_range hg R hz hd
    omega
  · have ho := double_odd_range hg R hz he
    omega
  · exact double_odd_injective hg R he hd (heq.symm.trans hdq)

include hg hl in
theorem double_edge_cases {i : Nat} (hi : i < 2*(k*l)) :
    ∃ e, e < k*l ∧ (i = 2*e ∨ i = 2*e+1) ∧ (DD i = 2*OD e ∨ DD i = IO e) := by
  have he : i/2 < k*l := by omega
  have heq : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  refine ⟨i/2, he, heq, ?_⟩
  have hp := double_edge_pair hg R hl he
  rcases heq with heq | heq <;> rcases hp with hp | hp
  · exact Or.inl ((congrArg DD heq).trans hp.1)
  · exact Or.inr ((congrArg DD heq).trans hp.1)
  · exact Or.inr ((congrArg DD heq).trans hp.2)
  · exact Or.inl ((congrArg DD heq).trans hp.2)

include hg hz hl in
theorem double_edges_bound {i : Nat} (hi : i < 2*(k*l)) :
    1 ≤ DD i ∧ DD i ≤ 2*(k*l) := by
  obtain ⟨e, he, _, hx⟩ := double_edge_cases hg R hl hi
  have ho := graceful_edge_bound hg he
  have hn := double_odd_range hg R hz he
  rcases hx with hx | hx <;> omega

include hg hz hl in
theorem double_pair_distinct {e : Nat} (he : e < k*l) : DD (2*e) ≠ DD (2*e+1) := by
  have hp := double_edge_pair hg R hl he
  have ho := double_odd_range hg R hz he
  rcases hp with hp | hp <;> rw [hp.1, hp.2] <;> omega

include hg hz hl in
theorem double_edges_injective {i j : Nat} (hi : i < 2*(k*l)) (hj : j < 2*(k*l))
    (hij : DD i = DD j) : i = j := by
  obtain ⟨e, he, hie, hdi⟩ := double_edge_cases hg R hl hi
  obtain ⟨d, hd, hjd, hdj⟩ := double_edge_cases hg R hl hj
  have hed := double_blocks_unique hg R hz he hd hdi (hij ▸ hdj)
  subst d
  have hn := double_pair_distinct hg R hz hl he
  rcases hie with hie | hie <;> rcases hjd with hjd | hjd
  · omega
  · rw [hie, hjd] at hij
    exact False.elim (hn hij)
  · rw [hie, hjd] at hij
    exact False.elim (hn hij.symm)
  · omega

include hg hz hl in
theorem double_edges_surjective {x : Nat} (hx : 1 ≤ x) (hxq : x ≤ 2*(k*l)) :
    ∃ i, i < 2*(k*l) ∧ DD i = x := by
  by_cases hm : x % 2 = 0
  · obtain ⟨e, he, hed⟩ := graceful_edges_coverage hg (d := x/2) (by omega) (by omega)
    have heq : 2*OD e = x := by omega
    rcases double_edge_pair hg R hl he with hp | hp
    · exact ⟨2*e, by omega, hp.1.trans heq⟩
    · exact ⟨2*e+1, by omega, hp.2.trans heq⟩
  · obtain ⟨t, ht, htq, htd⟩ := doubleOdd_surjective (q := k*l) hx (by omega) (by omega)
    obtain ⟨v, hv, hvt⟩ := graceful_label_coverage hg htq
    have hvr : v ≠ root := by intro hvr; subst v; omega
    obtain ⟨e, he, hce⟩ := R.child_surjective v hv hvr
    have heq : IO e = x := by dsimp only; rw [hce, hvt, htd]
    rcases double_edge_pair hg R hl he with hp | hp
    · exact ⟨2*e+1, by omega, hp.2.trans heq⟩
    · exact ⟨2*e, by omega, hp.1.trans heq⟩

include hg hz hl in
theorem double_graceful : Graceful k (2*l) (labelsFrom (2*(k*l)) DF) := by
  have hq : k*(2*l) = 2*(k*l) := by simp [Nat.mul_left_comm]
  rw [← hq]
  apply graceful_of_bijections k (2*l)
  · intro i hi
    have hb := doubleFn_bound hg R hz (i := i) (by omega)
    omega
  · intro i j hi hj heq
    exact doubleFn_injective hg R hz (by omega) (by omega) heq
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := doubleFn_surjective hg R hz (by omega : y ≤ 2*(k*l))
    exact ⟨i, by omega, hiy⟩
  · intro e he
    have hb := double_edges_bound hg R hz hl (by omega : e < 2*(k*l))
    change 1 ≤ DD e ∧ DD e ≤ k*(2*l)
    omega
  · intro e d he hd heq
    exact double_edges_injective hg R hz hl (by omega) (by omega) heq
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := double_edges_surjective hg R hz hl hy (by omega : y ≤ 2*(k*l))
    exact ⟨e, by omega, hey⟩

end DoubleEdges

theorem edgeDiff_labelsFrom {q l e : Nat} (f : Nat → Nat) (he : e < q) :
    edgeDiff l (labelsFrom q f) e = fnEdge l f e := by
  have hp := parent_le l e
  unfold edgeDiff fnEdge
  rw [labelsFrom_getD f (by omega), labelsFrom_getD f (by omega)]

theorem maximum_zero_endpoint {k l e v : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (he : e < k*l) (hm : edgeDiff l labels e = k*l)
    (hv : v = parent l e ∨ v = e+1) :
    ∃ labs, Graceful k l labs ∧ edgeDiff l labs e = k*l ∧ labs.getD v 0 = 0 := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  have hc : e+1 ≤ k*l := by omega
  have hvb : v ≤ k*l := by rcases hv with hv | hv <;> omega
  have hend := max_edge_endpoints (graceful_label_bound hg hp)
    (graceful_label_bound hg hc) hm
  have hz : labels.getD v 0 = 0 ∨ labels.getD v 0 = k*l := by
    rcases hv with hv | hv <;> rw [hv] <;> rcases hend with hend | hend <;> omega
  rcases hz with hz | hz
  · exact ⟨labels, hg, hm, hz⟩
  · refine ⟨complement (k*l) labels, graceful_complement hg,
      (edgeDiff_complement hg he).trans hm, ?_⟩
    unfold complement
    rw [getD_map_valid _ (by rw [graceful_length hg]; omega) 0 0, hz]
    simp

theorem double_zero_preserved {k l root : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (hr : root ≤ k*l)
    (hz : labels.getD root 0 = 0) : ZeroAt k (2*l) (2*root) := by
  let R := spiderRooting k l root hl hr
  let f := doubleFn (k*l) (fun v => labels.getD v 0) R.child R.even
  refine ⟨labelsFrom (2*(k*l)) f, double_graceful hg R hz hl, ?_⟩
  rw [labelsFrom_getD f (by omega)]
  exact doubleFn_root R hz

theorem double_maximum_inner {k l e : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (he : e < k*l)
    (hm : edgeDiff l labels e = k*l) (hz : labels.getD (parent l e) 0 = 0) :
    MaximumAt k (2*l) (2*e) := by
  have hp : parent l e ≤ k*l := Nat.le_trans (parent_le l e) (by omega)
  let R := spiderRooting k l (parent l e) hl hp
  let f := doubleFn (k*l) (fun v => labels.getD v 0) R.child R.even
  have hc : R.child e = e+1 := by
    rcases R.child_endpoint e he with hc | hc
    · exact False.elim ((R.child_ne_root e he) hc)
    · exact hc
  have hd := (double_edge_pair_outward hg R hl he hc).1
  refine ⟨labelsFrom (2*(k*l)) f, double_graceful hg R hz hl, ?_⟩
  rw [edgeDiff_labelsFrom f (by omega), hd, hm]
  simp [Nat.mul_left_comm]

theorem double_maximum_outer {k l e : Nat} {labels : List Nat}
    (hg : Graceful k l labels) (hl : 0 < l) (he : e < k*l)
    (hm : edgeDiff l labels e = k*l) (hz : labels.getD (e+1) 0 = 0) :
    MaximumAt k (2*l) (2*e+1) := by
  have hp : e+1 ≤ k*l := by omega
  let R := spiderRooting k l (e+1) hl hp
  let f := doubleFn (k*l) (fun v => labels.getD v 0) R.child R.even
  have hc : R.child e = parent l e := by
    rcases R.child_endpoint e he with hc | hc
    · exact hc
    · exact False.elim ((R.child_ne_root e he) hc)
  have hd := (double_edge_pair_inward hg R hl he hc).2
  refine ⟨labelsFrom (2*(k*l)) f, double_graceful hg R hz hl, ?_⟩
  rw [edgeDiff_labelsFrom f (by omega), hd, hm]
  simp [Nat.mul_left_comm]

/-- Every designated edge remains independently eligible to be maximum
after doubling every arm length.  No maximum-edge oracle is assumed for
the new spider. -/
theorem strong_double {k l : Nat} (hl : 0 < l) (hs : StronglyGraceful k l) :
    StronglyGraceful k (2*l) := by
  intro i hi
  have hq : k*(2*l) = 2*(k*l) := by simp [Nat.mul_left_comm]
  have he : i/2 < k*l := by omega
  obtain ⟨labels, hg, hm⟩ := hs (i/2) he
  by_cases hp : i % 2 = 0
  · obtain ⟨labs, hlg, hlm, hlz⟩ := maximum_zero_endpoint hg he hm (v := parent l (i/2)) (Or.inl rfl)
    have hi' : i = 2*(i/2) := by omega
    rw [hi']
    exact double_maximum_inner hlg hl he hlm hlz
  · obtain ⟨labs, hlg, hlm, hlz⟩ := maximum_zero_endpoint hg he hm (v := i/2+1) (Or.inr rfl)
    have hi' : i = 2*(i/2)+1 := by omega
    rw [hi']
    exact double_maximum_outer hlg hl he hlm hlz

end Spider.Subdivision
