import Spider.PathDefs
import Spider.Leaf
import Spider.HoleArithmetic
import Spider.AlphaReflection

/-!
# Balanced alpha paths for every admissible pair

The four constructions are proved for functional witnesses: the Walecki
base, the explicit central case, an outer prefix followed by a translated
smaller path, and reflection inside the two alpha classes.  Each witness
contains the vertex and actual consecutive-edge bijections, the alpha
coloring, and the prescribed endpoints.  Strong induction on `n+s` then
proves `hasBalanced` without assuming any construction rule.

The strengthened result retains zero at position `2*s` when `2*s+1≤n`,
and the largest label at position `2*s+1` when `2*s+2≤n`.
-/

namespace Spider.Paths
namespace BalancedConstruction

def delta (f : Nat → Nat) (e : Nat) : Nat := adiff (f e) (f (e+1))

/-- A functional certificate, strong enough to compose all four recursions. -/
structure Witness (n s : Nat) where
  f : Nat → Nat
  vb : ∀ i, i<2*n → f i<2*n
  vi : ∀ i j, i<2*n → j<2*n → f i=f j → i=j
  vs : ∀ y, y<2*n → ∃ i, i<2*n ∧ f i=y
  eb : ∀ e, e<2*n-1 → 1≤delta f e ∧ delta f e<2*n
  ei : ∀ e d, e<2*n-1 → d<2*n-1 → delta f e=delta f d → e=d
  es : ∀ y, 1≤y → y<2*n → ∃ e, e<2*n-1 ∧ delta f e=y
  color : ∀ i, i<2*n → if i%2=0 then f i<n else n≤f i
  first : f 0=s
  last : f (2*n-1)=n+s
  zero_anchor : 2*s+1≤n → f (2*s)=0
  max_anchor : 2*s+2≤n → f (2*s+1)=2*n-1

def Witness.list {n s : Nat} (w : Witness n s) : List Nat :=
  labelsFrom (2*n-1) w.f

theorem Witness.graceful {n s : Nat} (w : Witness n s) (hn : 0<n) :
    Graceful 1 (2*n-1) w.list := by
  unfold Witness.list
  have hc := graceful_of_bijections 1 (2*n-1) w.f
  simp only [Nat.one_mul] at hc
  apply hc
  · intro i hi
    have := w.vb i (by omega)
    omega
  · intro i j hi hj hij
    exact w.vi i j (by omega) (by omega) hij
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := w.vs y (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    have he' : e<2*n-1 := by simpa using he
    rw [path_parent he']
    have := w.eb e he'
    change 1≤delta w.f e ∧ delta w.f e≤2*n-1
    omega
  · intro e d he hd hed
    have he' : e<2*n-1 := by simpa using he
    have hd' : d<2*n-1 := by simpa using hd
    rw [path_parent he', path_parent hd'] at hed
    exact w.ei e d he' hd' hed
  · intro y hy0 hy
    obtain ⟨e, he, hey⟩ := w.es y hy0 (by omega)
    refine ⟨e, by omega, ?_⟩
    rw [path_parent he]
    exact hey

theorem Witness.alpha {n s : Nat} (w : Witness n s) (hn : 0<n) :
    Alpha 1 (2*n-1) (n-1) w.list := by
  intro e he
  have he' : e<2*n-1 := by simpa using List.mem_range.mp he
  rw [path_parent he']
  change Crosses (n-1) ((labelsFrom (2*n-1) w.f).getD e 0)
    ((labelsFrom (2*n-1) w.f).getD (e+1) 0)
  rw [labelsFrom_getD _ (by omega), labelsFrom_getD _ (by omega)]
  have h0 := w.color e (by omega)
  have h1 := w.color (e+1) (by omega)
  unfold Crosses
  split at h0 <;> split at h1 <;> omega

theorem Witness.balanced {n s : Nat} (w : Witness n s) (hn : 0<n) :
    Balanced n s w.list := by
  refine ⟨w.graceful hn, w.alpha hn, ?_, ?_⟩
  · change (labelsFrom (2*n-1) w.f).getD 0 0=s
    rw [labelsFrom_getD _ (by omega)]
    exact w.first
  · change (labelsFrom (2*n-1) w.f).getD (2*n-1) 0=n+s
    rw [labelsFrom_getD _ (Nat.le_refl _)]
    exact w.last

theorem zero_delta {n e : Nat} (_hn : 0<n) (he : e<2*n-1) :
    delta (Leaf.walecki (2*n-1)) e=2*n-1-e := by
  unfold delta
  rw [adiff_comm]
  simpa using Leaf.walecki_step (h := 0) (l := 2*n-1) he

def zeroWitness (n : Nat) (hn : 0<n) : Witness n 0 where
  f := Leaf.walecki (2*n-1)
  vb := by
    intro i hi
    have h : Leaf.walecki (2*n-1) i≤2*n-1 := by
      simpa only [Nat.zero_add] using
        Leaf.walecki_bound (h := 0) (l := 2*n-1) (i := i) (by omega)
    omega
  vi := by
    intro i j hi hj heq
    exact Leaf.walecki_injective (h := 0) (l := 2*n-1) (by omega) (by omega)
      (by simpa only [Nat.zero_add] using heq)
  vs := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := Leaf.walecki_outer_surjective
      (h := 0) (l := 2*n-1) (y := y) (by omega) (by omega)
    exact ⟨i, by omega, by simpa only [Nat.zero_add] using hiy⟩
  eb := by
    intro e he
    rw [zero_delta hn he]
    omega
  ei := by
    intro e d he hd hed
    rw [zero_delta hn he, zero_delta hn hd] at hed
    omega
  es := by
    intro y hy0 hy
    refine ⟨2*n-1-y, by omega, ?_⟩
    rw [zero_delta hn (by omega)]
    omega
  color := by
    intro i hi
    unfold Leaf.walecki
    split <;> omega
  first := by simp [Leaf.walecki]
  last := by
    unfold Leaf.walecki
    split <;> omega
  zero_anchor := by intro _; simp [Leaf.walecki]
  max_anchor := by intro _; simp [Leaf.walecki]

def critical (s i : Nat) : Nat :=
  if i≤2*s then
    if i%2=0 then s-i/2 else 3*s+2+i/2
  else
    if i%2=0 then 3*s+1-i/2 else s+1+i/2

theorem critical_delta {s e : Nat} (hs : 0<s) (he : e<4*s+1) :
    delta (critical s) e =
      if e<2*s then 2*s+2+e else if e=2*s then 2*s+1 else e-2*s := by
  unfold delta critical adiff
  split <;> split <;> split <;> split <;> split <;> (try split) <;> omega

def criticalWitness (s : Nat) (hs : 0<s) : Witness (2*s+1) s where
  f := critical s
  vb := by
    intro i hi
    unfold critical
    split <;> split <;> omega
  vi := by
    intro i j hi hj heq
    unfold critical at heq
    split at heq <;> split at heq <;> split at heq <;> split at heq <;> omega
  vs := by
    intro y hy
    by_cases h0 : y≤s
    · refine ⟨2*(s-y), by omega, ?_⟩
      have ha : 2*(s-y)≤2*s := by omega
      have hp : (2*(s-y))%2=0 := by omega
      simp only [critical, if_pos ha, if_pos hp]
      omega
    · by_cases h1 : y≤2*s
      · refine ⟨2*(3*s+1-y), by omega, ?_⟩
        have ha : ¬2*(3*s+1-y)≤2*s := by omega
        have hp : (2*(3*s+1-y))%2=0 := by omega
        simp only [critical, if_neg ha, if_pos hp]
        omega
      · by_cases h2 : y≤3*s+1
        · refine ⟨2*(y-s-1)+1, by omega, ?_⟩
          have ha : ¬2*(y-s-1)+1≤2*s := by omega
          have hp : (2*(y-s-1)+1)%2≠0 := by omega
          simp only [critical, if_neg ha, if_neg hp]
          omega
        · refine ⟨2*(y-3*s-2)+1, by omega, ?_⟩
          have ha : 2*(y-3*s-2)+1≤2*s := by omega
          have hp : (2*(y-3*s-2)+1)%2≠0 := by omega
          simp only [critical, if_pos ha, if_neg hp]
          omega
  eb := by
    intro e he
    rw [critical_delta hs (by omega)]
    split <;> (try split) <;> omega
  ei := by
    intro e d he hd hed
    rw [critical_delta hs (by omega), critical_delta hs (by omega)] at hed
    split at hed <;> split at hed <;> (try split at hed) <;> (try split at hed) <;> omega
  es := by
    intro y hy0 hy
    by_cases h0 : y≤2*s
    · refine ⟨2*s+y, by omega, ?_⟩
      rw [critical_delta hs (by omega)]
      have ha : ¬2*s+y<2*s := by omega
      have hb : 2*s+y≠2*s := by omega
      simp only [if_neg ha, if_neg hb]
      omega
    · by_cases h1 : y=2*s+1
      · refine ⟨2*s, by omega, ?_⟩
        rw [critical_delta hs (by omega)]
        simp [h1]
      · refine ⟨y-2*s-2, by omega, ?_⟩
        rw [critical_delta hs (by omega)]
        have ha : y-2*s-2<2*s := by omega
        rw [if_pos ha]
        omega
  color := by
    intro i hi
    unfold critical
    split <;> split <;> omega
  first := by simp [critical]
  last := by
    have heq : 2*(2*s+1)-1=4*s+1 := by omega
    rw [heq]
    have ha : ¬4*s+1≤2*s := by omega
    have hp : (4*s+1)%2≠0 := by omega
    simp only [critical, if_neg ha, if_neg hp]
    omega
  zero_anchor := by
    intro _
    have hp : (2*s)%2=0 := by omega
    simp only [critical, Nat.le_refl, if_true, if_pos hp]
    omega
  max_anchor := by intro h; omega

def prefixLabel (r s : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i<2*s+2 then
    if i%2=0 then s-i/2 else 2*r+s+1+i/2
  else f (i-(2*s+2))+s+1

theorem prefix_delta (r s : Nat) (w : Witness r s) (e : Nat) :
    delta (prefixLabel r s w.f) e =
      if e<2*s+1 then 2*r+1+e
      else if e=2*s+1 then 2*r else delta w.f (e-(2*s+2)) := by
  by_cases he : e<2*s+1
  · have h0 : e<2*s+2 := by omega
    have h1 : e+1<2*s+2 := by omega
    simp only [delta, prefixLabel, if_pos h0, if_pos h1, if_pos he]
    unfold adiff
    split <;> split <;> omega
  · by_cases heq : e=2*s+1
    · subst e
      have h0 : 2*s+1<2*s+2 := by omega
      have hp : (2*s+1)%2≠0 := by omega
      have hz : 2*s+1+1-(2*s+2)=0 := by omega
      simp only [delta, prefixLabel, if_pos h0, if_neg hp, hz,
        w.first, Nat.lt_irrefl, if_false, if_true]
      unfold adiff
      omega
    · have h0 : ¬e<2*s+2 := by omega
      have h1 : ¬e+1<2*s+2 := by omega
      have hnext : e+1-(2*s+2)=(e-(2*s+2))+1 := by omega
      simp only [delta, prefixLabel, if_neg h0, if_neg h1, if_neg he,
        if_neg heq, hnext, Nat.add_assoc]
      exact adiff_add _ _ (s+1)

def prefixWitness (r s : Nat) (hr : s<r) (w : Witness r s) :
    Witness (r+s+1) s where
  f := prefixLabel r s w.f
  vb := by
    intro i hi
    by_cases hp : i<2*s+2
    · simp only [prefixLabel, if_pos hp]
      split <;> omega
    · have hb := w.vb (i-(2*s+2)) (by omega)
      simp only [prefixLabel, if_neg hp]
      omega
  vi := by
    intro i j hi hj heq
    by_cases hip : i<2*s+2
    · by_cases hjp : j<2*s+2
      · simp only [prefixLabel, if_pos hip, if_pos hjp] at heq
        split at heq <;> split at heq <;> omega
      · have hb := w.vb (j-(2*s+2)) (by omega)
        simp only [prefixLabel, if_pos hip, if_neg hjp] at heq
        split at heq <;> omega
    · by_cases hjp : j<2*s+2
      · have hb := w.vb (i-(2*s+2)) (by omega)
        simp only [prefixLabel, if_neg hip, if_pos hjp] at heq
        split at heq <;> omega
      · simp only [prefixLabel, if_neg hip, if_neg hjp] at heq
        have heq' : w.f (i-(2*s+2))=w.f (j-(2*s+2)) := by omega
        have hv := w.vi (i-(2*s+2)) (j-(2*s+2)) (by omega) (by omega) heq'
        omega
  vs := by
    intro y hy
    by_cases hlo : y≤s
    · refine ⟨2*(s-y), by omega, ?_⟩
      have hp : 2*(s-y)<2*s+2 := by omega
      have he : (2*(s-y))%2=0 := by omega
      simp only [prefixLabel, if_pos hp, if_pos he]
      omega
    · by_cases hhi : 2*r+s+1≤y
      · refine ⟨2*(y-(2*r+s+1))+1, by omega, ?_⟩
        have hp : 2*(y-(2*r+s+1))+1<2*s+2 := by omega
        have he : (2*(y-(2*r+s+1))+1)%2≠0 := by omega
        simp only [prefixLabel, if_pos hp, if_neg he]
        omega
      · obtain ⟨i, hi, hiy⟩ := w.vs (y-s-1) (by omega)
        refine ⟨2*s+2+i, by omega, ?_⟩
        have hp : ¬2*s+2+i<2*s+2 := by omega
        have heq : 2*s+2+i-(2*s+2)=i := by omega
        simp only [prefixLabel, if_neg hp, heq, hiy]
        omega
  eb := by
    intro e he
    rw [prefix_delta]
    by_cases hp : e<2*s+1
    · rw [if_pos hp]
      omega
    · rw [if_neg hp]
      by_cases hq : e=2*s+1
      · rw [if_pos hq]
        omega
      · rw [if_neg hq]
        have hb := w.eb (e-(2*s+2)) (by omega)
        omega
  ei := by
    intro e d he hd hed
    rw [prefix_delta, prefix_delta] at hed
    by_cases hep : e<2*s+1
    · by_cases hdp : d<2*s+1
      · simp only [if_pos hep, if_pos hdp] at hed
        omega
      · simp only [if_pos hep, if_neg hdp] at hed
        by_cases hdq : d=2*s+1
        · rw [if_pos hdq] at hed
          omega
        · rw [if_neg hdq] at hed
          have hb := w.eb (d-(2*s+2)) (by omega)
          omega
    · by_cases hdp : d<2*s+1
      · simp only [if_neg hep, if_pos hdp] at hed
        by_cases heq : e=2*s+1
        · rw [if_pos heq] at hed
          omega
        · rw [if_neg heq] at hed
          have hb := w.eb (e-(2*s+2)) (by omega)
          omega
      · simp only [if_neg hep, if_neg hdp] at hed
        by_cases heq : e=2*s+1
        · rw [if_pos heq] at hed
          by_cases hdq : d=2*s+1
          · omega
          · rw [if_neg hdq] at hed
            have hb := w.eb (d-(2*s+2)) (by omega)
            omega
        · rw [if_neg heq] at hed
          by_cases hdq : d=2*s+1
          · rw [if_pos hdq] at hed
            have hb := w.eb (e-(2*s+2)) (by omega)
            omega
          · rw [if_neg hdq] at hed
            have hi := w.ei (e-(2*s+2)) (d-(2*s+2)) (by omega) (by omega) hed
            omega
  es := by
    intro y hy0 hy
    by_cases hylo : y<2*r
    · obtain ⟨e, he, hey⟩ := w.es y hy0 hylo
      refine ⟨2*s+2+e, by omega, ?_⟩
      rw [prefix_delta]
      have hp : ¬2*s+2+e<2*s+1 := by omega
      have hq : 2*s+2+e≠2*s+1 := by omega
      have heq : 2*s+2+e-(2*s+2)=e := by omega
      simp only [if_neg hp, if_neg hq, heq]
      exact hey
    · by_cases hybridge : y=2*r
      · refine ⟨2*s+1, by omega, ?_⟩
        rw [prefix_delta]
        simp [hybridge]
      · refine ⟨y-2*r-1, by omega, ?_⟩
        rw [prefix_delta]
        have hp : y-2*r-1<2*s+1 := by omega
        rw [if_pos hp]
        omega
  color := by
    intro i hi
    by_cases hp : i<2*s+2
    · simp only [prefixLabel, if_pos hp]
      split <;> omega
    · have hc := w.color (i-(2*s+2)) (by omega)
      have hmod : (i-(2*s+2))%2=i%2 := by omega
      rw [hmod] at hc
      simp only [prefixLabel, if_neg hp]
      split <;> split at hc <;> omega
  first := by simp [prefixLabel]
  last := by
    have hp : ¬2*(r+s+1)-1<2*s+2 := by omega
    have hi : 2*(r+s+1)-1-(2*s+2)=2*r-1 := by omega
    simp only [prefixLabel, if_neg hp, hi, w.last]
    omega
  zero_anchor := by
    intro _
    have hp : 2*s<2*s+2 := by omega
    have he : (2*s)%2=0 := by omega
    simp only [prefixLabel, if_pos hp, if_pos he]
    omega
  max_anchor := by
    intro _
    have hp : 2*s+1<2*s+2 := by omega
    have he : (2*s+1)%2≠0 := by omega
    simp only [prefixLabel, if_pos hp, if_neg he]
    omega

theorem Witness.crosses {n s : Nat} (w : Witness n s) (hn : 0<n)
    {e : Nat} (he : e<2*n-1) : Crosses (n-1) (w.f e) (w.f (e+1)) := by
  have h0 := w.color e (by omega)
  have h1 := w.color (e+1) (by omega)
  unfold Crosses
  split at h0 <;> split at h1 <;> omega

theorem reflection_delta {n s : Nat} (w : Witness n s) (hn : 0<n)
    {e : Nat} (he : e<2*n-1) :
    delta (fun i => alphaReflect (n-1) (2*n-1) (w.f i)) e = 2*n-delta w.f e := by
  have h0 := w.vb e (by omega)
  have h1 := w.vb (e+1) (by omega)
  have h := alphaReflect_difference (q := 2*n-1) (by omega : w.f e≤2*n-1)
    (by omega : w.f (e+1)≤2*n-1) (w.crosses hn he)
  have hq : 2*n-1+1=2*n := by omega
  simpa only [delta, hq] using h

def reflectWitness (n s : Nat) (hn : 0<n) (hs : s<n) (hr : n≤2*s)
    (w : Witness n (n-1-s)) : Witness n s where
  f := fun i => alphaReflect (n-1) (2*n-1) (w.f i)
  vb := by
    intro i hi
    have hb := w.vb i hi
    have h := alphaReflect_bound (cut := n-1) (q := 2*n-1)
      (by omega) (by omega : w.f i≤2*n-1)
    omega
  vi := by
    intro i j hi hj hij
    have h0 := w.vb i hi
    have h1 := w.vb j hj
    have heq := alphaReflect_injective (cut := n-1) (q := 2*n-1)
      (by omega) (by omega : w.f i≤2*n-1) (by omega : w.f j≤2*n-1) hij
    exact w.vi i j hi hj heq
  vs := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := alphaReflect_surjective (cut := n-1) (q := 2*n-1)
      (y := y) (by omega) (by omega)
    obtain ⟨i, hi, hix⟩ := w.vs x (by omega)
    exact ⟨i, hi, by rw [hix]; exact hxy⟩
  eb := by
    intro e he
    rw [reflection_delta w hn he]
    have h := w.eb e he
    omega
  ei := by
    intro e d he hd hed
    rw [reflection_delta w hn he, reflection_delta w hn hd] at hed
    have h0 := w.eb e he
    have h1 := w.eb d hd
    exact w.ei e d he hd (by omega)
  es := by
    intro y hy0 hy
    obtain ⟨e, he, hey⟩ := w.es (2*n-y) (by omega) (by omega)
    refine ⟨e, he, ?_⟩
    rw [reflection_delta w hn he, hey]
    omega
  color := by
    intro i hi
    have hc := w.color i hi
    have hb := w.vb i hi
    split
    · split at hc
      · have h := alphaReflect_low (q := 2*n-1) (by omega : w.f i≤n-1)
        omega
      · omega
    · split at hc
      · omega
      · have h := alphaReflect_high (cut := n-1) (q := 2*n-1)
          (by omega : n-1<w.f i) (by omega : w.f i≤2*n-1)
        omega
  first := by
    rw [w.first]
    unfold alphaReflect
    split <;> omega
  last := by
    rw [w.last]
    unfold alphaReflect
    split <;> omega
  zero_anchor := by intro h; omega
  max_anchor := by intro h; omega

theorem witness_exists (n s : Nat) (hn : 0<n) (hs : s<n) :
    Nonempty (Witness n s) := by
  apply HoleArithmetic.balanced_of_recursive_rules (fun n s => Nonempty (Witness n s))
    (n := n) (s := s) (hn := hn) (hs := hs)
  · intro n hn
    exact ⟨zeroWitness n hn⟩
  · intro s hs
    exact ⟨criticalWitness s hs⟩
  · intro n s hn hs hp hw
    obtain ⟨w⟩ := hw
    have hr : s<n-s-1 := by omega
    have heq : (n-s-1)+s+1=n := by omega
    have h : Nonempty (Witness ((n-s-1)+s+1) s) := ⟨prefixWitness (n-s-1) s hr w⟩
    simpa only [heq] using h
  · intro n s hn hs hr hw
    obtain ⟨w⟩ := hw
    exact ⟨reflectWitness n s hn hs hr w⟩

end BalancedConstruction

theorem hasBalanced (n s : Nat) (hn : 0<n) (hs : s<n) : HasBalanced n s := by
  obtain ⟨w⟩ := BalancedConstruction.witness_exists n s hn hs
  exact ⟨w.list, w.balanced hn⟩

theorem hasBalanced_of_lt (n s : Nat) (hs : s<n) : HasBalanced n s :=
  hasBalanced n s (by omega) hs

theorem hasBalanced_with_anchors (n s : Nat) (hn : 0<n) (hs : s<n) :
    ∃ xs, Balanced n s xs ∧
      (2*s+1≤n → xs.getD (2*s) 0=0) ∧
      (2*s+2≤n → xs.getD (2*s+1) 0=2*n-1) := by
  obtain ⟨w⟩ := BalancedConstruction.witness_exists n s hn hs
  refine ⟨w.list, w.balanced hn, ?_, ?_⟩
  · intro h
    change (labelsFrom (2*n-1) w.f).getD (2*s) 0=0
    rw [labelsFrom_getD _ (by omega)]
    exact w.zero_anchor h
  · intro h
    change (labelsFrom (2*n-1) w.f).getD (2*s+1) 0=2*n-1
    rw [labelsFrom_getD _ (by omega)]
    exact w.max_anchor h

end Spider.Paths
