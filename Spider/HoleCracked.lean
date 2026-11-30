import Spider.HolePaths
import Spider.AlphaReflection

namespace Spider.Paths

/-- A cracked alpha path: one missing high label, consecutive complete
differences, and the endpoints needed by the forced-prefix transfer.
`δ=0` is the odd-hole case; `δ=1` is the even-hole case. -/
structure Cracked (r b δ : Nat) (f : Nat → Nat) : Prop where
  vb : ∀ i, i < 2*r+δ → f i ≤ 2*r+δ ∧ f i ≠ 2*r+δ-b
  vi : ∀ i j, i < 2*r+δ → j < 2*r+δ → f i = f j → i=j
  vs : ∀ y, y ≤ 2*r+δ → y ≠ 2*r+δ-b → ∃ i, i < 2*r+δ ∧ f i=y
  eb : ∀ e, e < 2*r+δ-1 → 1 ≤ adiff (f e) (f (e+1)) ∧ adiff (f e) (f (e+1)) ≤ 2*r+δ-1
  ei : ∀ e d, e < 2*r+δ-1 → d < 2*r+δ-1 →
    adiff (f e) (f (e+1)) = adiff (f d) (f (d+1)) → e=d
  es : ∀ y, 1 ≤ y → y ≤ 2*r+δ-1 → ∃ e, e < 2*r+δ-1 ∧ adiff (f e) (f (e+1))=y
  cross : ∀ e, e < 2*r+δ-1 → Crosses (r-1) (f e) (f (e+1))
  first : f 0 = if δ=0 then 0 else 2*r+δ
  last : f (2*r+δ-1) = r+2*b-δ

def holeForced (r b i : Nat) : Nat :=
  if i%2=0 then r+b-1-i/2 else r+b-1+(i+1)/2

theorem holeForced_bound {r b δ i : Nat} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hr : 2*b ≤ r+δ) (hi : i < 2*b-δ) :
    r ≤ holeForced r b i ∧ holeForced r b i < r+(2*b-δ) := by
  unfold holeForced
  split <;> omega

theorem holeForced_injective {r b δ i j : Nat} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hr : 2*b ≤ r+δ) (hi : i < 2*b-δ) (hj : j < 2*b-δ)
    (he : holeForced r b i = holeForced r b j) : i=j := by
  unfold holeForced at he
  split at he <;> split at he <;> omega

theorem holeForced_surjective {r b δ y : Nat} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hr : 2*b ≤ r+δ) (hy : r ≤ y) (hyp : y < r+(2*b-δ)) :
    ∃ i, i < 2*b-δ ∧ holeForced r b i = y := by
  by_cases hlo : y ≤ r+b-1
  · refine ⟨2*(r+b-1-y), by omega, ?_⟩
    unfold holeForced
    split <;> omega
  · refine ⟨2*(y-(r+b-1))-1, by omega, ?_⟩
    unfold holeForced
    split <;> omega

theorem holeForced_difference {r b δ e : Nat} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hr : 2*b ≤ r+δ) (he : e+1 < 2*b-δ) :
    adiff (holeForced r b e) (holeForced r b (e+1)) = e+1 := by
  unfold holeForced adiff
  split <;> split <;> omega

theorem holeForced_cross {r b δ e : Nat} (hb : 1 ≤ b) (hd : δ ≤ 1)
    (hr : 2*b ≤ r+δ) (he : e+1 < 2*b-δ) :
    Crosses (r+b-1) (holeForced r b e) (holeForced r b (e+1)) := by
  unfold holeForced Crosses
  split <;> split <;> omega

def crackedToHoleFn (r b δ : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < 2*b-δ then holeForced r b i
  else alphaReflect (r-1) (2*r+2*b) (f (i-(2*b-δ)))

section CrackedTransfer

variable {r b δ : Nat} {f : Nat → Nat}
variable (hb : 1 ≤ b) (hd : δ ≤ 1) (hr : 2*b ≤ r+δ) (w : Cracked r b δ f)

local notation "P" => 2*b-δ
local notation "Q" => 2*r+δ
local notation "T" => 2*r+2*b
local notation "AF" => alphaReflect (r-1) T
local notation "CF" => crackedToHoleFn r b δ f

include hb hd hr in
theorem cracked_reflect_region {x : Nat} (hx : x ≤ Q) :
    AF x ≤ T ∧ (AF x < r ∨ r+P ≤ AF x) := by
  unfold alphaReflect
  split <;> omega

include hb hd hr in
theorem cracked_reflect_hole : AF (Q-b) = r+3*b-δ := by
  unfold alphaReflect
  split <;> omega

include hb hd hr w in
theorem crackedToHole_bound {i : Nat} (hi : i < T) :
    CF i ≤ T ∧ CF i ≠ r+3*b-δ := by
  unfold crackedToHoleFn
  split
  · have hh := holeForced_bound hb hd hr (i := i) (by omega)
    omega
  · have hw := w.vb (i-P) (by omega)
    have hh := cracked_reflect_region hb hd hr hw.1
    refine ⟨hh.1, ?_⟩
    intro he
    have heq : AF (f (i-P)) = AF (Q-b) := by rw [cracked_reflect_hole hb hd hr]; exact he
    have h := alphaReflect_injective (cut := r-1) (q := T)
      (by omega) (by omega) (by omega) heq
    exact hw.2 h

include hb hd hr w in
theorem crackedToHole_injective {i j : Nat} (hi : i < T) (hj : j < T)
    (he : CF i = CF j) : i=j := by
  unfold crackedToHoleFn at he
  split at he
  · split at he
    · exact holeForced_injective hb hd hr (by omega) (by omega) he
    · have hp := holeForced_bound hb hd hr (i := i) (by omega)
      have hq := cracked_reflect_region hb hd hr (w.vb (j-P) (by omega)).1
      omega
  · split at he
    · have hp := holeForced_bound hb hd hr (i := j) (by omega)
      have hq := cracked_reflect_region hb hd hr (w.vb (i-P) (by omega)).1
      omega
    · have hi' := w.vb (i-P) (by omega)
      have hj' := w.vb (j-P) (by omega)
      have hv := alphaReflect_injective (cut := r-1) (q := T)
        (by omega) (by omega) (by omega) he
      have h := w.vi (i-P) (j-P) (by omega) (by omega) hv
      omega

include hb hd hr w in
theorem crackedToHole_surjective {y : Nat} (hy : y ≤ T) (hne : y ≠ r+3*b-δ) :
    ∃ i, i < T ∧ CF i = y := by
  by_cases hmid : r ≤ y ∧ y < r+P
  · obtain ⟨i, hi, hiy⟩ := holeForced_surjective hb hd hr hmid.1 hmid.2
    refine ⟨i, by omega, ?_⟩
    simp only [crackedToHoleFn, if_pos hi, hiy]
  · have hsrc : AF y ≤ Q := by
      unfold alphaReflect
      split <;> omega
    have hne' : AF y ≠ Q-b := by
      intro he
      have hback := congrArg AF he
      rw [alphaReflect_involutive (by omega) hy, cracked_reflect_hole hb hd hr] at hback
      exact hne hback
    obtain ⟨j, hj, hjy⟩ := w.vs (AF y) hsrc hne'
    refine ⟨j+P, by omega, ?_⟩
    have hi : ¬ j+P < P := by omega
    have he : j+P-P = j := by omega
    simp only [crackedToHoleFn, if_neg hi, he, hjy]
    exact alphaReflect_involutive (by omega) hy

include hb hd hr w in
theorem crackedToHole_bridge :
    adiff (CF (P-1)) (CF P) = P ∧ Crosses (r+b-1) (CF (P-1)) (CF P) := by
  have hp : P-1 < P := by omega
  simp only [crackedToHoleFn, if_pos hp, Nat.lt_irrefl, if_false, Nat.sub_self, w.first]
  by_cases hd0 : δ=0
  · simp only [if_pos hd0]
    unfold holeForced alphaReflect adiff Crosses
    split <;> split <;> omega
  · have hd1 : δ=1 := by omega
    simp only [if_neg hd0]
    unfold holeForced alphaReflect adiff Crosses
    split <;> split <;> omega

include hb hd hr w in
theorem crackedToHole_prefix_difference {e : Nat} (he : e < P) :
    adiff (CF e) (CF (e+1)) = e+1 := by
  by_cases he1 : e+1 < P
  · simp only [crackedToHoleFn, if_pos he, if_pos he1]
    exact holeForced_difference hb hd hr he1
  · have he' : e = P-1 := by omega
    have he1' : e+1 = P := by omega
    rw [he1', he', (crackedToHole_bridge hb hd hr w).1]

include hb hd hr w in
theorem crackedToHole_tail_difference {e : Nat} (he : P ≤ e) (heq : e < T-1) :
    adiff (CF e) (CF (e+1)) = T+1-adiff (f (e-P)) (f (e-P+1)) := by
  have he0 : ¬ e < P := by omega
  have he1 : ¬ e+1 < P := by omega
  have hi : e-P < Q-1 := by omega
  have hj : e+1-P = e-P+1 := by omega
  simp only [crackedToHoleFn, if_neg he0, if_neg he1, hj]
  have hv := w.vb (e-P) (by omega)
  have hv' := w.vb (e-P+1) (by omega)
  exact alphaReflect_difference (by omega) (by omega) (w.cross (e-P) hi)

include hb hd hr w in
theorem crackedToHole_edges_bound {e : Nat} (he : e < T-1) :
    1 ≤ adiff (CF e) (CF (e+1)) ∧ adiff (CF e) (CF (e+1)) ≤ T ∧
      adiff (CF e) (CF (e+1)) ≠ P+1 := by
  by_cases hp : e < P
  · rw [crackedToHole_prefix_difference hb hd hr w hp]
    omega
  · rw [crackedToHole_tail_difference hb hd hr w (by omega) he]
    have hh := w.eb (e-P) (by omega)
    omega

include hb hd hr w in
theorem crackedToHole_edges_injective {e d : Nat} (he : e < T-1) (hd' : d < T-1)
    (hed : adiff (CF e) (CF (e+1)) = adiff (CF d) (CF (d+1))) : e=d := by
  by_cases hep : e < P
  · rw [crackedToHole_prefix_difference hb hd hr w hep] at hed
    by_cases hdp : d < P
    · rw [crackedToHole_prefix_difference hb hd hr w hdp] at hed
      omega
    · rw [crackedToHole_tail_difference hb hd hr w (by omega) hd'] at hed
      have hh := w.eb (d-P) (by omega)
      omega
  · rw [crackedToHole_tail_difference hb hd hr w (by omega) he] at hed
    have hh := w.eb (e-P) (by omega)
    by_cases hdp : d < P
    · rw [crackedToHole_prefix_difference hb hd hr w hdp] at hed
      omega
    · rw [crackedToHole_tail_difference hb hd hr w (by omega) hd'] at hed
      have hh' := w.eb (d-P) (by omega)
      have heq : adiff (f (e-P)) (f (e-P+1)) = adiff (f (d-P)) (f (d-P+1)) := by omega
      have hi := w.ei (e-P) (d-P) (by omega) (by omega) heq
      omega

include hb hd hr w in
theorem crackedToHole_edges_surjective {y : Nat} (hy0 : 1 ≤ y) (hy : y ≤ T) (hne : y ≠ P+1) :
    ∃ e, e < T-1 ∧ adiff (CF e) (CF (e+1)) = y := by
  by_cases hlo : y ≤ P
  · refine ⟨y-1, by omega, ?_⟩
    rw [crackedToHole_prefix_difference hb hd hr w (by omega)]
    omega
  · obtain ⟨d, hd', hdy⟩ := w.es (T+1-y) (by omega) (by omega)
    refine ⟨d+P, by omega, ?_⟩
    rw [crackedToHole_tail_difference hb hd hr w (by omega) (by omega)]
    have hi : d+P-P = d := by omega
    rw [hi, hdy]
    omega

include hb hd hr w in
theorem crackedToHole_crosses {e : Nat} (he : e < T-1) :
    Crosses (r+b-1) (CF e) (CF (e+1)) := by
  by_cases hp : e < P
  · by_cases he1 : e+1 < P
    · simp only [crackedToHoleFn, if_pos hp, if_pos he1]
      exact holeForced_cross hb hd hr he1
    · have he' : e=P-1 := by omega
      have he1' : e+1=P := by omega
      rw [he1', he']
      exact (crackedToHole_bridge hb hd hr w).2
  · have he0 : ¬ e < P := by omega
    have he1 : ¬ e+1 < P := by omega
    have hj : e+1-P = e-P+1 := by omega
    have hv := w.vb (e-P) (by omega)
    have hv' := w.vb (e-P+1) (by omega)
    have hc := w.cross (e-P) (by omega)
    simp only [crackedToHoleFn, if_neg he0, if_neg he1, hj]
    unfold alphaReflect Crosses at *
    split <;> split <;> omega

include hb hd hr w in
theorem crackedToHole_correct :
    Hole (r+b-1) (2*b+1-δ) (labelsFrom (T-1) CF) := by
  have hm : 2*(r+b-1)+1 = T-1 := by omega
  have htop : 2*(r+b-1)+2 = T := by omega
  have hhole : (r+b-1)+(2*b+1-δ) = r+3*b-δ := by omega
  have hdiff : 2*b+1-δ = P+1 := by omega
  rw [← hm]
  apply hole_of_bijections
  · intro i hi
    simpa only [htop, hhole] using crackedToHole_bound hb hd hr w (i := i) (by omega)
  · intro i j hi hj hij
    exact crackedToHole_injective hb hd hr w (by omega) (by omega) hij
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := crackedToHole_surjective hb hd hr w (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    simpa only [htop, hdiff] using crackedToHole_edges_bound hb hd hr w (e := e) (by omega)
  · intro e d he hd' hed
    exact crackedToHole_edges_injective hb hd hr w (by omega) (by omega) hed
  · intro y hy0 hy hne
    obtain ⟨e, he, hey⟩ := crackedToHole_edges_surjective hb hd hr w hy0 (by omega) (by omega)
    exact ⟨e, by omega, hey⟩
  · intro e he
    exact crackedToHole_crosses hb hd hr w (by omega)
  · have hp : 0 < P := by omega
    simp [crackedToHoleFn, hp, holeForced]
  · rw [hm]
    have hp : ¬ T-1 < P := by omega
    have hi : T-1-P = Q-1 := by omega
    simp only [crackedToHoleFn, if_neg hp, hi, w.last]
    unfold alphaReflect
    split <;> omega

end CrackedTransfer

end Spider.Paths
