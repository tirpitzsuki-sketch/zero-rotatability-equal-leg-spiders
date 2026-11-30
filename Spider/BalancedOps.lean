import Spider.BalancedPaths
import Spider.Subdivision

/-! # Exact operations on balanced alpha paths -/

namespace Spider.Paths

def pathDelta (f : Nat → Nat) (e : Nat) : Nat := adiff (f e) (f (e+1))

/-- Functional form of `Balanced`, with no assumptions about the location of
special edges.  Every field is transferred to the actual list predicate. -/
structure BalancedFn (n a : Nat) where
  f : Nat → Nat
  vb : ∀ i, i < 2*n → f i < 2*n
  vi : ∀ i j, i < 2*n → j < 2*n → f i = f j → i = j
  vs : ∀ y, y < 2*n → ∃ i, i < 2*n ∧ f i = y
  eb : ∀ e, e < 2*n-1 → 1 ≤ pathDelta f e ∧ pathDelta f e < 2*n
  ei : ∀ e d, e < 2*n-1 → d < 2*n-1 → pathDelta f e = pathDelta f d → e = d
  es : ∀ y, 1 ≤ y → y < 2*n → ∃ e, e < 2*n-1 ∧ pathDelta f e = y
  cross : ∀ e, e < 2*n-1 → Crosses (n-1) (f e) (f (e+1))
  first : f 0 = a
  last : f (2*n-1) = n+a

def BalancedFn.list {n a : Nat} (w : BalancedFn n a) : List Nat := labelsFrom (2*n-1) w.f

theorem BalancedFn.toBalanced {n a : Nat} (w : BalancedFn n a) (hn : 0 < n) :
    Balanced n a w.list := by
  have hg : Graceful 1 (2*n-1) w.list := by
    unfold BalancedFn.list
    have hcreate := graceful_of_bijections 1 (2*n-1) w.f
    simp only [Nat.one_mul] at hcreate
    apply hcreate
    · intro i hi
      have := w.vb i (by omega)
      omega
    · intro i j hi hj heq
      exact w.vi i j (by omega) (by omega) heq
    · intro y hy
      obtain ⟨i, hi, hiy⟩ := w.vs y (by omega)
      exact ⟨i, by omega, hiy⟩
    · intro e he
      have he' : e < 2*n-1 := by omega
      rw [path_parent he']
      have hd := w.eb e he'
      change 1 ≤ pathDelta w.f e ∧ pathDelta w.f e ≤ 2*n-1
      omega
    · intro e d he hd heq
      rw [path_parent (by omega : e < 2*n-1), path_parent (by omega : d < 2*n-1)] at heq
      exact w.ei e d (by omega) (by omega) heq
    · intro y hy₀ hy₁
      obtain ⟨e, he, hey⟩ := w.es y hy₀ (by omega)
      refine ⟨e, by omega, ?_⟩
      rw [path_parent he]
      exact hey
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro e he
    have he' : e < 2*n-1 := by simpa using List.mem_range.mp he
    rw [path_parent he']
    change Crosses (n-1) ((labelsFrom (2*n-1) w.f).getD e 0)
      ((labelsFrom (2*n-1) w.f).getD (e+1) 0)
    rw [labelsFrom_getD _ (by omega), labelsFrom_getD _ (by omega)]
    exact w.cross e he'
  · change (labelsFrom (2*n-1) w.f).getD 0 0 = a
    rw [labelsFrom_getD _ (by omega)]
    exact w.first
  · change (labelsFrom (2*n-1) w.f).getD (2*n-1) 0 = n+a
    rw [labelsFrom_getD _ (Nat.le_refl _)]
    exact w.last

theorem BalancedFn.list_delta {n a e : Nat} (w : BalancedFn n a) (he : e < 2*n-1) :
    edgeDiff (2*n-1) w.list e = pathDelta w.f e := by
  rw [path_edge _ he]
  change adiff ((labelsFrom (2*n-1) w.f).getD e 0)
    ((labelsFrom (2*n-1) w.f).getD (e+1) 0) = pathDelta w.f e
  rw [labelsFrom_getD _ (by omega), labelsFrom_getD _ (by omega)]
  rfl

def BalancedFn.ofBalanced {n a : Nat} {xs : List Nat} (hn : 0 < n)
    (hB : Balanced n a xs) : BalancedFn n a where
  f := fun i => xs.getD i 0
  vb := by
    intro i hi
    have h := graceful_label_bound hB.1 (v := i) (by omega)
    omega
  vi := by
    intro i j hi hj heq
    exact Subdivision.graceful_label_injective hB.1 (by omega) (by omega) heq
  vs := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := graceful_label_coverage hB.1 (x := y) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    have h := Subdivision.graceful_edge_bound hB.1 (e := e) (by omega)
    rw [path_edge xs he] at h
    change 1 ≤ pathDelta (fun i => xs.getD i 0) e ∧ pathDelta (fun i => xs.getD i 0) e < 2*n
    dsimp [pathDelta]
    omega
  ei := by
    intro e d he hd heq
    apply Subdivision.graceful_edge_injective hB.1 (by omega) (by omega)
    rw [path_edge xs he, path_edge xs hd]
    exact heq
  es := by
    intro y hy₀ hy₁
    obtain ⟨e, he, hey⟩ := graceful_edges_coverage hB.1 (d := y) hy₀ (by omega)
    have he' : e < 2*n-1 := by omega
    rw [path_edge xs he'] at hey
    exact ⟨e, he', hey⟩
  cross := by
    intro e he
    have hc := hB.2.1 e (List.mem_range.mpr (by omega))
    rw [path_parent he] at hc
    exact hc
  first := hB.2.2.1
  last := hB.2.2.2

theorem hasBalancedFn (n a : Nat) (hn : 0 < n) (ha : a < n) : Nonempty (BalancedFn n a) := by
  obtain ⟨xs, hB⟩ := hasBalanced n a hn ha
  exact ⟨BalancedFn.ofBalanced hn hB⟩

def HasBalancedMaximum (n a j : Nat) : Prop :=
  ∃ xs, Balanced n a xs ∧ j < 2*n-1 ∧ edgeDiff (2*n-1) xs j = 2*n-1

theorem balancedMaximum_of_fn {n a j : Nat} (w : BalancedFn n a) (hn : 0 < n)
    (hj : j < 2*n-1) (hm : pathDelta w.f j = 2*n-1) : HasBalancedMaximum n a j := by
  exact ⟨w.list, w.toBalanced hn, hj, (w.list_delta hj).trans hm⟩

def raiseHigh (n h x : Nat) : Nat := if x < n then x else x+h

theorem raiseHigh_injective (n h x y : Nat)
    (heq : raiseHigh n h x = raiseHigh n h y) : x = y := by
  dsimp [raiseHigh] at heq
  split at heq <;> split at heq <;> omega

theorem raiseHigh_difference {n t x y : Nat} (hn : 0 < n)
    (hc : Crosses (n-1) x y) :
    adiff (raiseHigh n (2*t) x) (raiseHigh n (2*t) y) = adiff x y + 2*t := by
  dsimp [raiseHigh, adiff]
  rcases hc with hc | hc <;> split <;> split <;> omega

theorem raiseHigh_crosses {n t x y : Nat} (hn : 0 < n)
    (hc : Crosses (n-1) x y) :
    Crosses (n+t-1) (raiseHigh n (2*t) x) (raiseHigh n (2*t) y) := by
  dsimp [raiseHigh, Crosses]
  rcases hc with hc | hc <;> split <;> split <;> omega

def tailFn (n t : Nat) (f g : Nat → Nat) (i : Nat) : Nat :=
  if i < 2*n then raiseHigh n (2*t) (f i) else n+g (i-2*n)

section Tail

variable {n t a : Nat} (w : BalancedFn n a) (u : BalancedFn t a)
variable (hn : 0 < n) (ht : 0 < t) (ha : a < n) (hat : a < t)

local notation "EF" => tailFn n t w.f u.f

theorem tailFn_old {i : Nat} (hi : i < 2*n) : EF i = raiseHigh n (2*t) (w.f i) := by
  simp [tailFn, hi]

theorem tailFn_tail {i : Nat} : EF (2*n+i) = n+u.f i := by
  simp [tailFn, show ¬2*n+i < 2*n by omega]

include hn ht ha hat in
theorem tailFn_delta {e : Nat} (he : e < 2*(n+t)-1) :
    pathDelta EF e =
      if e < 2*n-1 then pathDelta w.f e + 2*t
      else if e = 2*n-1 then 2*t else pathDelta u.f (e-2*n) := by
  by_cases heold : e < 2*n-1
  · rw [if_pos heold]
    dsimp [pathDelta]
    rw [tailFn_old w u (by omega), tailFn_old w u (by omega)]
    exact raiseHigh_difference hn (w.cross e heold)
  · rw [if_neg heold]
    by_cases hebridge : e = 2*n-1
    · rw [if_pos hebridge]
      have he₁ : e+1 = 2*n := by omega
      dsimp [pathDelta]
      rw [tailFn_old w u (by omega), he₁, hebridge, w.last]
      have hz : EF (2*n) = n+a := by simpa only [Nat.add_zero, u.first] using tailFn_tail w u (i := 0)
      rw [hz]
      dsimp [raiseHigh, adiff]
      split <;> omega
    · rw [if_neg hebridge]
      have he₂ : 2*n ≤ e := by omega
      dsimp [pathDelta, tailFn]
      rw [if_neg (by omega : ¬e < 2*n), if_neg (by omega : ¬e+1 < 2*n)]
      rw [show e+1-2*n = (e-2*n)+1 by omega]
      rw [Nat.add_comm n, Nat.add_comm n]
      exact adiff_add _ _ n

include hn ht in
theorem tailFn_vb {i : Nat} (hi : i < 2*(n+t)) : EF i < 2*(n+t) := by
  by_cases h : i < 2*n
  · have hv := w.vb i h
    rw [tailFn_old w u h]
    dsimp [raiseHigh]
    split <;> omega
  · have hv := u.vb (i-2*n) (by omega)
    simp only [tailFn, if_neg h]
    omega

include hn ht in
theorem tailFn_vi {i j : Nat} (hi : i < 2*(n+t)) (hj : j < 2*(n+t))
    (heq : EF i = EF j) : i = j := by
  by_cases hiold : i < 2*n <;> by_cases hjold : j < 2*n
  · rw [tailFn_old w u hiold, tailFn_old w u hjold] at heq
    exact w.vi i j hiold hjold (raiseHigh_injective _ _ _ _ heq)
  · have hvi := w.vb i hiold
    have hvj := u.vb (j-2*n) (by omega)
    simp only [tailFn, if_pos hiold, if_neg hjold] at heq
    dsimp [raiseHigh] at heq
    split at heq <;> omega
  · have hvi := u.vb (i-2*n) (by omega)
    have hvj := w.vb j hjold
    simp only [tailFn, if_neg hiold, if_pos hjold] at heq
    dsimp [raiseHigh] at heq
    split at heq <;> omega
  · simp only [tailFn, if_neg hiold, if_neg hjold] at heq
    have hh := u.vi (i-2*n) (j-2*n) (by omega) (by omega) (by omega)
    omega

include hn ht in
theorem tailFn_vs {y : Nat} (hy : y < 2*(n+t)) : ∃ i, i < 2*(n+t) ∧ EF i = y := by
  by_cases hlo : y < n
  · obtain ⟨i, hi, hiy⟩ := w.vs y (by omega)
    refine ⟨i, by omega, ?_⟩
    rw [tailFn_old w u hi, hiy]
    simp [raiseHigh, hlo]
  · by_cases hhi : n+2*t ≤ y
    · obtain ⟨i, hi, hiy⟩ := w.vs (y-2*t) (by omega)
      refine ⟨i, by omega, ?_⟩
      rw [tailFn_old w u hi, hiy]
      dsimp [raiseHigh]
      split <;> omega
    · obtain ⟨i, hi, hiy⟩ := u.vs (y-n) (by omega)
      refine ⟨2*n+i, by omega, ?_⟩
      rw [tailFn_tail, hiy]
      omega

include hn ht ha hat in
theorem tailFn_eb {e : Nat} (he : e < 2*(n+t)-1) :
    1 ≤ pathDelta EF e ∧ pathDelta EF e < 2*(n+t) := by
  rw [tailFn_delta w u hn ht ha hat he]
  split
  · next h => have hb := w.eb e h; omega
  · split
    · omega
    · have hb := u.eb (e-2*n) (by omega)
      omega

include hn ht ha hat in
theorem tailFn_ei {e d : Nat} (he : e < 2*(n+t)-1) (hd : d < 2*(n+t)-1)
    (heq : pathDelta EF e = pathDelta EF d) : e = d := by
  rw [tailFn_delta w u hn ht ha hat he, tailFn_delta w u hn ht ha hat hd] at heq
  split at heq <;> split at heq <;> (try split at heq) <;> (try split at heq)
  all_goals try have hwe := w.eb e (by omega)
  all_goals try have hwd := w.eb d (by omega)
  all_goals try have hue := u.eb (e-2*n) (by omega)
  all_goals try have hud := u.eb (d-2*n) (by omega)
  all_goals first
    | exact w.ei e d (by omega) (by omega) (by omega)
    | have hh := u.ei (e-2*n) (d-2*n) (by omega) (by omega) (by omega); omega
    | omega

include hn ht ha hat in
theorem tailFn_es {y : Nat} (hy₀ : 1 ≤ y) (hy₁ : y < 2*(n+t)) :
    ∃ e, e < 2*(n+t)-1 ∧ pathDelta EF e = y := by
  by_cases hsmall : y < 2*t
  · obtain ⟨e, he, hey⟩ := u.es y hy₀ hsmall
    refine ⟨2*n+e, by omega, ?_⟩
    rw [tailFn_delta w u hn ht ha hat (by omega)]
    simp only [show ¬2*n+e < 2*n-1 by omega, if_false,
      show ¬2*n+e = 2*n-1 by omega, Nat.add_sub_cancel_left]
    exact hey
  · by_cases hbridge : y = 2*t
    · refine ⟨2*n-1, by omega, ?_⟩
      rw [tailFn_delta w u hn ht ha hat (by omega)]
      simp [hbridge]
    · obtain ⟨e, he, hey⟩ := w.es (y-2*t) (by omega) (by omega)
      refine ⟨e, by omega, ?_⟩
      rw [tailFn_delta w u hn ht ha hat (by omega), if_pos he, hey]
      omega

include hn ht ha hat in
theorem tailFn_cross {e : Nat} (he : e < 2*(n+t)-1) :
    Crosses (n+t-1) (EF e) (EF (e+1)) := by
  by_cases heold : e < 2*n-1
  · rw [tailFn_old w u (by omega), tailFn_old w u (by omega)]
    exact raiseHigh_crosses hn (w.cross e heold)
  · by_cases hebridge : e = 2*n-1
    · have h₁ : e+1 = 2*n := by omega
      rw [tailFn_old w u (by omega), h₁, hebridge, w.last]
      have hz : EF (2*n) = n+a := by simpa only [Nat.add_zero, u.first] using tailFn_tail w u (i := 0)
      rw [hz]
      dsimp [raiseHigh, Crosses]
      split <;> omega
    · have hcross := u.cross (e-2*n) (by omega)
      dsimp [tailFn]
      rw [if_neg (by omega : ¬e < 2*n), if_neg (by omega : ¬e+1 < 2*n)]
      rw [show e+1-2*n = (e-2*n)+1 by omega]
      dsimp [Crosses] at *
      omega

def tailWitness : BalancedFn (n+t) a where
  f := EF
  vb := fun i hi => tailFn_vb w u hn ht hi
  vi := fun i j hi hj h => tailFn_vi w u hn ht hi hj h
  vs := fun y hy => tailFn_vs w u hn ht hy
  eb := fun e he => tailFn_eb w u hn ht ha hat he
  ei := fun e d he hd h => tailFn_ei w u hn ht ha hat he hd h
  es := fun y hy₀ hy₁ => tailFn_es w u hn ht ha hat hy₀ hy₁
  cross := fun e he => tailFn_cross w u hn ht ha hat he
  first := by
    rw [tailFn_old w u (by omega), w.first]
    simp [raiseHigh, ha]
  last := by
    have hlast : 2*(n+t)-1 = 2*n+(2*t-1) := by omega
    rw [hlast, tailFn_tail, u.last]
    omega

end Tail

theorem tailMaximum {n t a j : Nat} (hn : 0 < n) (ha : a < n) (hat : a < t)
    (hmax : HasBalancedMaximum n a j) : HasBalancedMaximum (n+t) a j := by
  obtain ⟨xs, hB, hj, hm⟩ := hmax
  let w := BalancedFn.ofBalanced hn hB
  obtain ⟨u⟩ := hasBalancedFn t a (by omega) hat
  let z := tailWitness w u hn (by omega) ha hat
  apply balancedMaximum_of_fn z (by omega) (by omega)
  change pathDelta (tailFn n t w.f u.f) j = 2*(n+t)-1
  rw [tailFn_delta w u hn (by omega) ha hat (by omega), if_pos hj]
  have hmf : pathDelta w.f j = 2*n-1 := by
    simpa only [path_edge xs hj, pathDelta, BalancedFn.ofBalanced] using hm
  rw [hmf]
  omega

theorem tailMaximum_zero_or {n t a j : Nat} (hn : 0 < n) (ha : a < n)
    (ht : t = 0 ∨ a < t) (hmax : HasBalancedMaximum n a j) :
    HasBalancedMaximum (n+t) a j := by
  rcases ht with ht | ht
  · subst t
    simpa only [Nat.add_zero] using hmax
  · exact tailMaximum hn ha ht hmax

def reverseComplementFn (n : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  2*n-1-f (2*n-1-i)

section ReverseComplement

variable {n a : Nat} (w : BalancedFn n a) (hn : 0 < n) (ha : a < n)

local notation "RF" => reverseComplementFn n w.f

include hn in
theorem reverseComplementFn_delta {e : Nat} (he : e < 2*n-1) :
    pathDelta RF e = pathDelta w.f (2*n-2-e) := by
  have h₀ : 2*n-1-e = (2*n-2-e)+1 := by omega
  have h₁ : 2*n-1-(e+1) = 2*n-2-e := by omega
  have hb₀ := w.vb (2*n-2-e) (by omega)
  have hb₁ := w.vb ((2*n-2-e)+1) (by omega)
  dsimp [pathDelta, reverseComplementFn]
  rw [h₀, h₁, adiff_complement (by omega) (by omega), adiff_comm]

def reverseWitness : BalancedFn n (n-1-a) where
  f := RF
  vb := by
    intro i hi
    dsimp [reverseComplementFn]
    omega
  vi := by
    intro i j hi hj heq
    have hb₀ := w.vb (2*n-1-i) (by omega)
    have hb₁ := w.vb (2*n-1-j) (by omega)
    dsimp [reverseComplementFn] at heq
    have hij := w.vi (2*n-1-i) (2*n-1-j) (by omega) (by omega) (by omega)
    omega
  vs := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := w.vs (2*n-1-y) (by omega)
    refine ⟨2*n-1-i, by omega, ?_⟩
    dsimp [reverseComplementFn]
    rw [show 2*n-1-(2*n-1-i) = i by omega, hiy]
    omega
  eb := by
    intro e he
    rw [reverseComplementFn_delta w hn he]
    exact w.eb _ (by omega)
  ei := by
    intro e d he hd heq
    rw [reverseComplementFn_delta w hn he, reverseComplementFn_delta w hn hd] at heq
    have hij := w.ei (2*n-2-e) (2*n-2-d) (by omega) (by omega) heq
    omega
  es := by
    intro y hy₀ hy₁
    obtain ⟨e, he, hey⟩ := w.es y hy₀ hy₁
    refine ⟨2*n-2-e, by omega, ?_⟩
    rw [reverseComplementFn_delta w hn (by omega), show 2*n-2-(2*n-2-e) = e by omega]
    exact hey
  cross := by
    intro e he
    have h₀ : 2*n-1-e = (2*n-2-e)+1 := by omega
    have h₁ : 2*n-1-(e+1) = 2*n-2-e := by omega
    have hb₀ := w.vb (2*n-2-e) (by omega)
    have hb₁ := w.vb ((2*n-2-e)+1) (by omega)
    have hc := w.cross (2*n-2-e) (by omega)
    dsimp [reverseComplementFn]
    rw [h₀, h₁]
    dsimp [Crosses] at *
    omega
  first := by
    dsimp [reverseComplementFn]
    rw [w.last]
    omega
  last := by
    dsimp [reverseComplementFn]
    rw [Nat.sub_self, w.first]
    omega

end ReverseComplement

theorem reverseMaximum {n a j : Nat} (hn : 0 < n) (ha : a < n)
    (hmax : HasBalancedMaximum n a j) : HasBalancedMaximum n (n-1-a) (2*n-2-j) := by
  obtain ⟨xs, hB, hj, hm⟩ := hmax
  let w := BalancedFn.ofBalanced hn hB
  let z := reverseWitness w hn ha
  apply balancedMaximum_of_fn z hn (by omega)
  change pathDelta (reverseComplementFn n w.f) (2*n-2-j) = 2*n-1
  rw [reverseComplementFn_delta w hn (by omega), show 2*n-2-(2*n-2-j) = j by omega]
  simpa only [path_edge xs hj, pathDelta, BalancedFn.ofBalanced] using hm

theorem prependMaximum {n t a j : Nat} (hn : 0 < n) (ha : a < n)
    (hlegal : n-a ≤ t) (hmax : HasBalancedMaximum n a j) :
    HasBalancedMaximum (n+t) (a+t) (j+2*t) := by
  have hj : j < 2*n-1 := by obtain ⟨xs, hB, hj, hm⟩ := hmax; exact hj
  have hr := reverseMaximum hn ha hmax
  have he := tailMaximum (t := t) hn (by omega) (by omega) hr
  have hr' := reverseMaximum (by omega) (by omega) he
  have haeq : (n+t)-1-(n-1-a) = a+t := by omega
  have hjeq : 2*(n+t)-2-(2*n-2-j) = j+2*t := by omega
  simpa only [haeq, hjeq] using hr'

theorem prependMaximum_zero_or {n t a j : Nat} (hn : 0 < n) (ha : a < n)
    (hlegal : t = 0 ∨ n-a ≤ t) (hmax : HasBalancedMaximum n a j) :
    HasBalancedMaximum (n+t) (a+t) (j+2*t) := by
  rcases hlegal with hlegal | hlegal
  · subst t
    simpa only [Nat.add_zero, Nat.mul_zero] using hmax
  · exact prependMaximum hn ha hlegal hmax

end Spider.Paths
