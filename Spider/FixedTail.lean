import Spider.BalancedOps
import Spider.Transfer

namespace Spider.Paths.FixedTail

def Shape (a x : Nat) : Prop :=
  x=a+1 ∨ x<a ∨ (5*a≤x ∧ x<6*a) ∨ x=4*a

def code (a i : Nat) : Nat :=
  if i=0 then a+1 else if i≤a then i-1 else if i≤2*a then 4*a+i-1 else 4*a

def values (a : Nat) : List Nat := (List.range (2*a+2)).map (code a)

theorem code_shape {a i : Nat} (ha : 3≤a) (_hi : i<2*a+2) : Shape a (code a i) := by
  unfold code Shape
  split <;> (try split) <;> (try split) <;> omega

theorem code_injective {a i j : Nat} (ha : 3≤a) (hi : i<2*a+2) (hj : j<2*a+2)
    (hij : code a i=code a j) : i=j := by
  unfold code at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;> omega

theorem code_surjective {a x : Nat} (ha : 3≤a) (hx : Shape a x) :
    ∃ i, i<2*a+2 ∧ code a i=x := by
  rcases hx with hx | hx | hx | hx
  · exact ⟨0, by omega, by simp [code, hx]⟩
  · refine ⟨x+1, by omega, ?_⟩
    simp only [code, show x+1≠0 by omega, if_false, show x+1≤a by omega, if_true]
    omega
  · refine ⟨x-4*a+1, by omega, ?_⟩
    have h0 : x-4*a+1≠0 := by omega
    have h1 : ¬x-4*a+1≤a := by omega
    have h2 : x-4*a+1≤2*a := by omega
    simp only [code, if_neg h0, if_neg h1, if_pos h2]
    omega
  · refine ⟨2*a+1, by omega, ?_⟩
    have h0 : 2*a+1≠0 := by omega
    have h1 : ¬2*a+1≤a := by omega
    have h2 : ¬2*a+1≤2*a := by omega
    simp only [code, if_neg h0, if_neg h1, if_neg h2]
    exact hx.symm

theorem mem_values {a x : Nat} (ha : 3≤a) : x∈values a ↔ Shape a x := by
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := List.mem_map.mp hx
    rw [← hix]
    exact code_shape ha (List.mem_range.mp hi)
  · intro hx
    obtain ⟨i, hi, hix⟩ := code_surjective ha hx
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hix⟩

theorem values_nodup {a : Nat} (ha : 3≤a) : (values a).Nodup := by
  apply nodup_map_of_injOn (code a) List.nodup_range
  intro i hi j hj hij
  exact code_injective ha (List.mem_range.mp hi) (List.mem_range.mp hj) hij

structure Witness (a d : Nat) where
  f : Nat → Nat
  shape : ∀ i, i≤2*a+1 → Shape a (f i)
  vi : ∀ i j, i≤2*a+1 → j≤2*a+1 → f i=f j → i=j
  vs : ∀ x, Shape a x → ∃ i, i≤2*a+1 ∧ f i=x
  db : ∀ e, e<2*a+1 → 4*a-1≤pathDelta f e ∧ pathDelta f e<6*a
  di : ∀ e j, e<2*a+1 → j<2*a+1 → pathDelta f e=pathDelta f j → e=j
  ds : ∀ y, 4*a-1≤y → y<6*a → ∃ e, e<2*a+1 ∧ pathDelta f e=y
  cross : ∀ e, e<2*a+1 → Crosses (3*a-1) (f e) (f (e+1))
  first : f 0=a+1
  penultimate : f (2*a)=1
  last : f (2*a+1)=4*a
  maximum : pathDelta f (2*a+1-d)=6*a-1

def Good (a d : Nat) (xs : List Nat) : Prop :=
  xs.Perm (values a) ∧
  (edgeDiffs 1 (2*a+1) xs).Perm (List.range' (4*a-1) (2*a+1)) ∧
  Alpha 1 (2*a+1) (3*a-1) xs ∧
  xs.getD 0 0=a+1 ∧ xs.getD (2*a) 0=1 ∧ xs.getD (2*a+1) 0=4*a ∧
  edgeDiff (2*a+1) xs (2*a+1-d)=6*a-1

instance (a d : Nat) (xs : List Nat) : Decidable (Good a d xs) := by
  unfold Good
  infer_instance

def ofGood {a d : Nat} (ha : 3≤a) (hd : 1≤d) (hdq : d≤2*a+1)
    (xs : List Nat) (hg : Good a d xs) : Witness a d := by
  obtain ⟨hp, hdiff, hα, hf, hpen, hl, hmax⟩ := hg
  have hlen : xs.length=2*a+2 := by simpa [values] using hp.length_eq
  have hnd := hp.symm.nodup (values_nodup ha)
  have hdnd := hdiff.symm.nodup (List.nodup_range')
  refine { f := fun i => xs.getD i 0
           shape := ?_, vi := ?_, vs := ?_
           db := ?_, di := ?_, ds := ?_, cross := ?_, first := hf
           penultimate := hpen, last := hl, maximum := ?_ }
  · intro i hi
    exact (mem_values ha).mp (hp.mem_iff.mp (getD_mem (by omega) 0))
  · intro i j hi hj hij
    exact nodup_getD_injective hnd (by omega) (by omega) hij
  · intro x hx
    have hm : x∈xs := hp.mem_iff.mpr ((mem_values ha).mpr hx)
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hm
    exact ⟨i, by omega, by simpa [hi] using hix⟩
  · intro e he
    have hm : edgeDiff (2*a+1) xs e∈edgeDiffs 1 (2*a+1) xs :=
      List.mem_map.mpr ⟨e, List.mem_range.mpr (by omega), rfl⟩
    have hr := List.mem_range'_1.mp (hdiff.mem_iff.mp hm)
    rw [path_edge xs he] at hr
    change 4*a-1≤adiff (xs.getD e 0) (xs.getD (e+1) 0) ∧
      adiff (xs.getD e 0) (xs.getD (e+1) 0)<6*a
    omega
  · intro e j he hj hej
    apply nodup_getD_injective hdnd (by simp [edgeDiffs]; omega) (by simp [edgeDiffs]; omega)
    rw [edgeDiffs_getD xs (by omega), edgeDiffs_getD xs (by omega), path_edge xs he, path_edge xs hj]
    exact hej
  · intro y hy0 hy
    have hm : y∈edgeDiffs 1 (2*a+1) xs := hdiff.mem_iff.mpr
      (List.mem_range'_1.mpr (by omega))
    obtain ⟨e, he, hey⟩ := List.mem_map.mp hm
    have he' : e<2*a+1 := by simpa using List.mem_range.mp he
    refine ⟨e, he', ?_⟩
    rw [path_edge xs he'] at hey
    exact hey
  · intro e he
    have h := hα e (List.mem_range.mpr (by omega))
    rw [path_parent he] at h
    exact h
  · rw [path_edge xs (show 2*a+1-d<2*a+1 by omega)] at hmax
    exact hmax

theorem Witness.not_last {a d i : Nat} (w : Witness a d) (hi : i≤2*a) : w.f i≠4*a := by
  intro heq
  have h := w.vi i (2*a+1) (by omega) (by omega) (heq.trans w.last.symm)
  omega

theorem Witness.pre_shape {a d i : Nat} (w : Witness a d) (hi : i≤2*a) :
    w.f i=a+1 ∨ w.f i<a ∨ (5*a≤w.f i ∧ w.f i<6*a) := by
  have hs := w.shape i (by omega)
  have hn := w.not_last hi
  unfold Shape at hs
  omega

theorem Witness.last_delta {a d : Nat} (w : Witness a d) (ha : 1≤a) :
    pathDelta w.f (2*a)=4*a-1 := by
  simp only [pathDelta, w.penultimate, w.last, adiff]
  omega

theorem Witness.nonlast_delta {a d e : Nat} (w : Witness a d) (ha : 1≤a)
    (he : e<2*a) : 4*a≤pathDelta w.f e ∧ pathDelta w.f e<6*a := by
  have hb := w.db e (by omega)
  have hn : pathDelta w.f e≠4*a-1 := by
    intro h
    have := w.di e (2*a) (by omega) (by omega) (h.trans (w.last_delta ha).symm)
    omega
  omega

def six (a i : Nat) : Nat :=
  if i=0 then a+4 else if i=1 then 5*a+16 else if i=2 then a+2
  else if i=3 then 5*a+15 else if i=4 then a else 5*a+17

theorem six_cases {a i : Nat} (hi : i<6) :
    (i=0 ∧ six a i=a+4) ∨ (i=1 ∧ six a i=5*a+16) ∨
    (i=2 ∧ six a i=a+2) ∨ (i=3 ∧ six a i=5*a+15) ∨
    (i=4 ∧ six a i=a) ∨ (i=5 ∧ six a i=5*a+17) := by
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hh with h | h | h | h | h | h <;> subst i <;> simp [six]

def stepFn (a : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i<6 then six a i else if i≤2*a+6 then raiseHigh (3*a) 18 (f (i-6)) else 4*a+12

theorem stepFn_small {a i : Nat} {f : Nat → Nat} (hi : i<6) :
    stepFn a f i=six a i := by simp only [stepFn, if_pos hi]

theorem stepFn_old {a i : Nat} {f : Nat → Nat} (hi : i≤2*a) :
    stepFn a f (i+6)=raiseHigh (3*a) 18 (f i) := by
  simp only [stepFn, show ¬i+6<6 by omega, if_false,
    show i+6≤2*a+6 by omega, if_true, Nat.add_sub_cancel]

theorem stepFn_last (a : Nat) (f : Nat → Nat) : stepFn a f (2*a+7)=4*a+12 := by
  simp only [stepFn, show ¬2*a+7<6 by omega, if_false,
    show ¬2*a+7≤2*a+6 by omega]

theorem stepFn_old_image {a d i : Nat} (w : Witness a d) (ha : 3≤a) (hi : i≤2*a) :
    stepFn a w.f (i+6)=a+1 ∨ stepFn a w.f (i+6)<a ∨
      (5*a+18≤stepFn a w.f (i+6) ∧ stepFn a w.f (i+6)<6*a+18) := by
  have hs := w.pre_shape hi
  rw [stepFn_old hi]
  unfold raiseHigh
  split <;> omega

theorem stepFn_shape {a d i : Nat} (w : Witness a d) (ha : 3≤a) (hi : i≤2*(a+3)+1) :
    Shape (a+3) (stepFn a w.f i) := by
  by_cases hs : i<6
  · have hc := six_cases (a := a) hs
    rw [stepFn_small hs]
    unfold Shape
    omega
  · by_cases ho : i≤2*a+6
    · have hh : i=(i-6)+6 := by omega
      have hc := stepFn_old_image w ha (i := i-6) (by omega)
      rw [← hh] at hc
      unfold Shape
      omega
    · have hh : i=2*a+7 := by omega
      rw [hh, stepFn_last]
      unfold Shape
      omega

theorem stepFn_vi {a d i j : Nat} (w : Witness a d) (ha : 3≤a)
    (hi : i≤2*(a+3)+1) (hj : j≤2*(a+3)+1)
    (hij : stepFn a w.f i=stepFn a w.f j) : i=j := by
  by_cases his : i<6 <;> by_cases hjs : j<6
  · have hi' := six_cases (a := a) his
    have hj' := six_cases (a := a) hjs
    rw [stepFn_small his, stepFn_small hjs] at hij
    omega
  · have hi' := six_cases (a := a) his
    rw [stepFn_small his] at hij
    by_cases hjo : j≤2*a+6
    · have hj' := stepFn_old_image w ha (i := j-6) (by omega)
      rw [show j-6+6=j by omega] at hj'
      omega
    · rw [show j=2*a+7 by omega, stepFn_last] at hij
      omega
  · have hj' := six_cases (a := a) hjs
    rw [stepFn_small hjs] at hij
    by_cases hio : i≤2*a+6
    · have hi' := stepFn_old_image w ha (i := i-6) (by omega)
      rw [show i-6+6=i by omega] at hi'
      omega
    · rw [show i=2*a+7 by omega, stepFn_last] at hij
      omega
  · by_cases hio : i≤2*a+6 <;> by_cases hjo : j≤2*a+6
    · have hii : i=i-6+6 := by omega
      have hjj : j=j-6+6 := by omega
      rw [hii, hjj, stepFn_old (by omega), stepFn_old (by omega)] at hij
      have ho := raiseHigh_injective (3*a) 18 _ _ hij
      have h := w.vi (i-6) (j-6) (by omega) (by omega) ho
      omega
    · have hi' := stepFn_old_image w ha (i := i-6) (by omega)
      rw [show i-6+6=i by omega] at hi'
      rw [show j=2*a+7 by omega, stepFn_last] at hij
      omega
    · have hj' := stepFn_old_image w ha (i := j-6) (by omega)
      rw [show j-6+6=j by omega] at hj'
      rw [show i=2*a+7 by omega, stepFn_last] at hij
      omega
    · omega

theorem stepFn_vs {a d x : Nat} (w : Witness a d) (ha : 3≤a)
    (hx : Shape (a+3) x) : ∃ i, i≤2*(a+3)+1 ∧ stepFn a w.f i=x := by
  rcases hx with hx | hx | hx | hx
  · exact ⟨0, by omega, by simp [stepFn, six]; omega⟩
  · by_cases hxa : x<a
    · obtain ⟨i, hi, hix⟩ := w.vs x (Or.inr (Or.inl hxa))
      have hi' : i≤2*a := by
        by_cases hh : i=2*a+1
        · rw [hh, w.last] at hix; omega
        · omega
      refine ⟨i+6, by omega, ?_⟩
      rw [stepFn_old hi', hix]
      simp only [raiseHigh, show x<3*a by omega, if_true]
    · have hh : x=a ∨ x=a+1 ∨ x=a+2 := by omega
      rcases hh with hh | hh | hh
      · exact ⟨4, by omega, by simp [stepFn, six, hh]⟩
      · refine ⟨6, by omega, ?_⟩
        have h := stepFn_old (f := w.f) (a := a) (i := 0) (by omega)
        simp only [Nat.zero_add, w.first, raiseHigh, show a+1<3*a by omega, if_true] at h
        omega
      · exact ⟨2, by omega, by simp [stepFn, six, hh]⟩
  · by_cases hh : x<5*a+18
    · have hcases : x=5*a+15 ∨ x=5*a+16 ∨ x=5*a+17 := by omega
      rcases hcases with h | h | h
      · exact ⟨3, by omega, by simp [stepFn, six, h]⟩
      · exact ⟨1, by omega, by simp [stepFn, six, h]⟩
      · exact ⟨5, by omega, by simp [stepFn, six, h]⟩
    · have hshape : Shape a (x-18) := Or.inr (Or.inr (Or.inl (by omega)))
      obtain ⟨i, hi, hix⟩ := w.vs (x-18) hshape
      have hi' : i≤2*a := by
        by_cases h : i=2*a+1
        · rw [h, w.last] at hix; omega
        · omega
      refine ⟨i+6, by omega, ?_⟩
      rw [stepFn_old hi', hix]
      simp only [raiseHigh, show ¬x-18<3*a by omega, if_false]
      omega
  · refine ⟨2*a+7, by omega, ?_⟩
    rw [stepFn_last]
    omega

def sixRank (i : Nat) : Nat :=
  if i=0 then 0 else if i=1 then 2 else if i=2 then 1
  else if i=3 then 3 else if i=4 then 5 else 4

theorem sixRank_bound {i : Nat} (_hi : i<6) : sixRank i<6 := by
  unfold sixRank
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem sixRank_involution {i : Nat} (hi : i<6) : sixRank (sixRank i)=i := by
  have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases hh with h | h | h | h | h | h <;> subst i <;> decide

theorem step_delta_small {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<6) :
    pathDelta (stepFn a w.f) e=4*a+12+sixRank e := by
  have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
  rcases hh with h | h | h | h | h | h <;> subst e <;>
    simp [pathDelta, stepFn, six, sixRank, w.first, raiseHigh,
      show a+1<3*a by omega, show 6≤2*a+6 by omega, adiff] <;> omega

theorem step_delta_old {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<2*a) :
    pathDelta (stepFn a w.f) (e+6)=pathDelta w.f e+18 := by
  unfold pathDelta
  rw [show e+6+1=(e+1)+6 by omega, stepFn_old (by omega), stepFn_old (by omega)]
  exact raiseHigh_difference (n := 3*a) (t := 9) (by omega) (w.cross e (by omega))

theorem step_delta_last {a d : Nat} (w : Witness a d) (ha : 3≤a) :
    pathDelta (stepFn a w.f) (2*a+6)=4*a+11 := by
  unfold pathDelta
  rw [show 2*a+6+1=2*a+7 by omega, stepFn_old (by omega), stepFn_last, w.penultimate]
  simp only [raiseHigh, show 1<3*a by omega, if_true, adiff]
  omega

theorem step_delta {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<2*(a+3)+1) :
    pathDelta (stepFn a w.f) e=
      if e<6 then 4*a+12+sixRank e
      else if e<2*a+6 then pathDelta w.f (e-6)+18 else 4*a+11 := by
  by_cases hs : e<6
  · rw [if_pos hs]
    exact step_delta_small w ha hs
  · rw [if_neg hs]
    by_cases ho : e<2*a+6
    · rw [if_pos ho]
      have h := step_delta_old w ha (e := e-6) (by omega)
      simpa only [show e-6+6=e by omega] using h
    · rw [if_neg ho, show e=2*a+6 by omega]
      exact step_delta_last w ha

theorem stepFn_db {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<2*(a+3)+1) :
    4*(a+3)-1≤pathDelta (stepFn a w.f) e ∧ pathDelta (stepFn a w.f) e<6*(a+3) := by
  rw [step_delta w ha he]
  split
  · have := sixRank_bound (i := e) (by assumption)
    omega
  · split
    · have := w.nonlast_delta (by omega) (e := e-6) (by omega)
      omega
    · omega

theorem stepFn_di {a d e j : Nat} (w : Witness a d) (ha : 3≤a)
    (he : e<2*(a+3)+1) (hj : j<2*(a+3)+1)
    (hij : pathDelta (stepFn a w.f) e=pathDelta (stepFn a w.f) j) : e=j := by
  rw [step_delta w ha he, step_delta w ha hj] at hij
  by_cases hes : e<6 <;> by_cases hjs : j<6
  · rw [if_pos hes, if_pos hjs] at hij
    have hh : sixRank e=sixRank j := by omega
    have := congrArg sixRank hh
    rw [sixRank_involution hes, sixRank_involution hjs] at this
    exact this
  · rw [if_pos hes, if_neg hjs] at hij
    have := sixRank_bound hes
    split at hij
    · have := w.nonlast_delta (by omega) (e := j-6) (by omega)
      omega
    · omega
  · rw [if_neg hes, if_pos hjs] at hij
    have := sixRank_bound hjs
    split at hij
    · have := w.nonlast_delta (by omega) (e := e-6) (by omega)
      omega
    · omega
  · rw [if_neg hes, if_neg hjs] at hij
    split at hij <;> split at hij
    · have ho := w.di (e-6) (j-6) (by omega) (by omega) (by omega)
      omega
    · have := w.nonlast_delta (by omega) (e := e-6) (by omega)
      omega
    · have := w.nonlast_delta (by omega) (e := j-6) (by omega)
      omega
    · omega

theorem stepFn_ds {a d y : Nat} (w : Witness a d) (ha : 3≤a)
    (hy₀ : 4*(a+3)-1≤y) (hy₁ : y<6*(a+3)) :
    ∃ e, e<2*(a+3)+1 ∧ pathDelta (stepFn a w.f) e=y := by
  by_cases hz : y=4*a+11
  · exact ⟨2*a+6, by omega, (step_delta_last w ha).trans hz.symm⟩
  · by_cases hs : y<4*a+18
    · have hi : y-(4*a+12)<6 := by omega
      refine ⟨sixRank (y-(4*a+12)), by have := sixRank_bound hi; omega, ?_⟩
      rw [step_delta_small w ha (sixRank_bound hi), sixRank_involution hi]
      omega
    · obtain ⟨e, he, hey⟩ := w.ds (y-18) (by omega) (by omega)
      have he' : e<2*a := by
        by_cases hh : e=2*a
        · rw [hh, w.last_delta (by omega)] at hey
          omega
        · omega
      refine ⟨e+6, by omega, ?_⟩
      rw [step_delta_old w ha he', hey]
      omega

theorem stepFn_cross {a d e : Nat} (w : Witness a d) (ha : 3≤a)
    (he : e<2*(a+3)+1) : Crosses (3*(a+3)-1) (stepFn a w.f e) (stepFn a w.f (e+1)) := by
  by_cases hs : e<6
  · have hh : e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e=4 ∨ e=5 := by omega
    rcases hh with h | h | h | h | h | h <;> subst e <;>
      simp [stepFn, six, w.first, raiseHigh, show a+1<3*a by omega,
        show 6≤2*a+6 by omega, Crosses] <;> omega
  · by_cases ho : e<2*a+6
    · have hi : e=e-6+6 := by omega
      rw [hi, show e-6+6+1=(e-6+1)+6 by omega,
        stepFn_old (by omega), stepFn_old (by omega)]
      have h := raiseHigh_crosses (n := 3*a) (t := 9) (by omega) (w.cross (e-6) (by omega))
      simpa only [show 3*a+9-1=3*(a+3)-1 by omega] using h
    · have hh : e=2*a+6 := by omega
      rw [hh, show 2*a+6+1=2*a+7 by omega, stepFn_old (by omega), stepFn_last, w.penultimate]
      simp only [raiseHigh, show 1<3*a by omega, if_true, Crosses]
      omega

def stepWitness {a d : Nat} (w : Witness a d) (ha : 3≤a)
    (hd : 2≤d) (hdq : d≤2*a+1) : Witness (a+3) d where
  f := stepFn a w.f
  shape := fun i hi => stepFn_shape w ha hi
  vi := fun i j hi hj hij => stepFn_vi w ha hi hj hij
  vs := fun x hx => stepFn_vs w ha hx
  db := fun e he => stepFn_db w ha he
  di := fun e j he hj hij => stepFn_di w ha he hj hij
  ds := fun y hy₀ hy₁ => stepFn_ds w ha hy₀ hy₁
  cross := fun e he => stepFn_cross w ha he
  first := by simp [stepFn, six]
  penultimate := by
    rw [show 2*(a+3)=2*a+6 by omega, stepFn_old (by omega), w.penultimate]
    simp only [raiseHigh, show 1<3*a by omega, if_true]
  last := by
    rw [show 2*(a+3)+1=2*a+7 by omega, stepFn_last]
    omega
  maximum := by
    rw [show 2*(a+3)+1-d=(2*a+1-d)+6 by omega, step_delta_old w ha (by omega), w.maximum]
    omega

-- BEGIN FINITE TAIL SEEDS

def seed_8_3 : Witness 8 3 :=
  ofGood (by decide) (by decide) (by decide)
    [9, 41, 7, 40, 5, 42, 6, 44, 3, 43, 4, 46, 2, 45, 0, 47, 1, 32] (by decide)

def seed_8_4 : Witness 8 4 :=
  ofGood (by decide) (by decide) (by decide)
    [9, 41, 7, 40, 5, 42, 6, 44, 2, 45, 4, 43, 3, 47, 0, 46, 1, 32] (by decide)

def seed_8_5 : Witness 8 5 :=
  ofGood (by decide) (by decide) (by decide)
    [9, 41, 7, 40, 5, 42, 6, 44, 3, 43, 4, 46, 0, 47, 2, 45, 1, 32] (by decide)

def seed_8_6 : Witness 8 6 :=
  ofGood (by decide) (by decide) (by decide)
    [9, 41, 7, 40, 5, 42, 6, 44, 4, 43, 2, 47, 0, 46, 3, 45, 1, 32] (by decide)

def seed_8_7 : Witness 8 7 :=
  ofGood (by decide) (by decide) (by decide)
    [9, 41, 5, 43, 6, 40, 7, 42, 3, 46, 0, 47, 2, 44, 4, 45, 1, 32] (by decide)

def seed_9_3 : Witness 9 3 :=
  ofGood (by decide) (by decide) (by decide)
    [10, 46, 8, 45, 6, 47, 7, 49, 5, 48, 3, 50, 4, 52, 2, 51, 0, 53, 1, 36] (by decide)

def seed_9_4 : Witness 9 4 :=
  ofGood (by decide) (by decide) (by decide)
    [10, 46, 8, 45, 6, 47, 7, 49, 4, 48, 5, 51, 2, 50, 3, 53, 0, 52, 1, 36] (by decide)

def seed_9_5 : Witness 9 5 :=
  ofGood (by decide) (by decide) (by decide)
    [10, 46, 8, 45, 6, 47, 7, 49, 5, 48, 3, 50, 4, 52, 0, 53, 2, 51, 1, 36] (by decide)

def seed_9_6 : Witness 9 6 :=
  ofGood (by decide) (by decide) (by decide)
    [10, 46, 6, 48, 7, 45, 8, 47, 4, 50, 5, 49, 2, 53, 0, 52, 3, 51, 1, 36] (by decide)

def seed_9_7 : Witness 9 7 :=
  ofGood (by decide) (by decide) (by decide)
    [10, 46, 8, 45, 6, 47, 7, 49, 5, 48, 3, 52, 0, 53, 2, 50, 4, 51, 1, 36] (by decide)

def seed_10_3 : Witness 10 3 :=
  ofGood (by decide) (by decide) (by decide)
    [11, 51, 9, 50, 7, 52, 8, 54, 5, 53, 6, 56, 3, 55, 4, 58, 2, 57, 0, 59, 1, 40] (by decide)

def seed_10_4 : Witness 10 4 :=
  ofGood (by decide) (by decide) (by decide)
    [11, 51, 9, 50, 7, 52, 8, 54, 6, 53, 4, 55, 5, 57, 2, 56, 3, 59, 0, 58, 1, 40] (by decide)

def seed_10_5 : Witness 10 5 :=
  ofGood (by decide) (by decide) (by decide)
    [11, 51, 9, 50, 7, 52, 8, 54, 5, 53, 6, 56, 3, 55, 4, 58, 0, 59, 2, 57, 1, 40] (by decide)

def seed_10_6 : Witness 10 6 :=
  ofGood (by decide) (by decide) (by decide)
    [11, 51, 9, 50, 7, 52, 8, 54, 4, 56, 5, 53, 6, 55, 2, 59, 0, 58, 3, 57, 1, 40] (by decide)

def seed_10_7 : Witness 10 7 :=
  ofGood (by decide) (by decide) (by decide)
    [11, 51, 7, 53, 8, 50, 9, 52, 5, 55, 6, 54, 3, 58, 0, 59, 2, 56, 4, 57, 1, 40] (by decide)

-- END FINITE TAIL SEEDS

theorem small_tail_exists {a d : Nat} (ha₀ : 8≤a) (ha₁ : a≤10)
    (hd₀ : 3≤d) (hd₁ : d≤7) : Nonempty (Witness a d) := by
  have hac : a=8 ∨ a=9 ∨ a=10 := by omega
  have hdc : d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases hac with ha | ha | ha <;> subst a
  · rcases hdc with hd | hd | hd | hd | hd <;> subst d
    · exact ⟨seed_8_3⟩
    · exact ⟨seed_8_4⟩
    · exact ⟨seed_8_5⟩
    · exact ⟨seed_8_6⟩
    · exact ⟨seed_8_7⟩
  · rcases hdc with hd | hd | hd | hd | hd <;> subst d
    · exact ⟨seed_9_3⟩
    · exact ⟨seed_9_4⟩
    · exact ⟨seed_9_5⟩
    · exact ⟨seed_9_6⟩
    · exact ⟨seed_9_7⟩
  · rcases hdc with hd | hd | hd | hd | hd <;> subst d
    · exact ⟨seed_10_3⟩
    · exact ⟨seed_10_4⟩
    · exact ⟨seed_10_5⟩
    · exact ⟨seed_10_6⟩
    · exact ⟨seed_10_7⟩

theorem tail_exists (a d : Nat) (ha : 8≤a) (hd₀ : 3≤d) (hd₁ : d≤7) :
    Nonempty (Witness a d) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hsmall : a≤10
    · exact small_tail_exists ha hsmall hd₀ hd₁
    · obtain ⟨w⟩ := ih (a-3) (by omega) (by omega)
      have z := stepWitness w (by omega) (by omega) (by omega)
      rw [show a-3+3=a by omega] at z
      exact ⟨z⟩

def frontFn (a i : Nat) : Nat :=
  if i=0 then a else if i%2=1 then 3*a+i/2+(if a≤i/2 then 1 else 0) else 3*a-i/2

def fullFn (a : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i<4*a-2 then frontFn a i else f (i-(4*a-2))

theorem fullFn_front {a d i : Nat} (w : Witness a d) (ha : 3≤a) (hi : i≤4*a-2) :
    fullFn a w.f i=frontFn a i := by
  by_cases hh : i<4*a-2
  · simp only [fullFn, if_pos hh]
  · have heq : i=4*a-2 := by omega
    have hm : (4*a-2)%2=0 := by omega
    have hd : (4*a-2)/2=2*a-1 := by omega
    simp only [heq, fullFn, Nat.lt_irrefl, if_false, Nat.sub_self, w.first, frontFn,
      show ¬4*a-2=0 by omega, if_false, hm, show ¬(0:Nat)=1 by decide, hd]
    omega

theorem fullFn_tail {a d i : Nat} (w : Witness a d) :
    fullFn a w.f (4*a-2+i)=w.f i := by
  simp only [fullFn, show ¬4*a-2+i<4*a-2 by omega, if_false, Nat.add_sub_cancel_left]

theorem front_bound {a i : Nat} (ha : 3≤a) (hi : i<4*a-2) : frontFn a i<6*a := by
  unfold frontFn
  split <;> (try split) <;> (try split) <;> omega

theorem front_disjoint {a i x : Nat} (ha : 3≤a) (hi : i<4*a-2)
    (hx : Shape a x) : frontFn a i≠x := by
  unfold frontFn
  unfold Shape at hx
  split <;> (try split) <;> (try split) <;> omega

theorem front_injective {a i j : Nat} (ha : 3≤a) (hi : i<4*a-2) (hj : j<4*a-2)
    (hij : frontFn a i=frontFn a j) : i=j := by
  unfold frontFn at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;> omega

theorem front_surjective {a x : Nat} (ha : 3≤a) (hx : x<6*a) (hno : ¬Shape a x) :
    ∃ i, i<4*a-2 ∧ frontFn a i=x := by
  unfold Shape at hno
  by_cases heq : x=a
  · exact ⟨0, by omega, by simp [frontFn, heq]⟩
  · by_cases hlow : x<3*a
    · refine ⟨2*(3*a-x), by omega, ?_⟩
      have h0 : ¬2*(3*a-x)=0 := by omega
      have hodd : ¬(2*(3*a-x))%2=1 := by omega
      simp only [frontFn, if_neg h0, if_neg hodd]
      omega
    · by_cases hgap : x<4*a
      · refine ⟨2*(x-3*a)+1, by omega, ?_⟩
        have h0 : ¬2*(x-3*a)+1=0 := by omega
        have hodd : (2*(x-3*a)+1)%2=1 := by omega
        have hhalf : (2*(x-3*a)+1)/2=x-3*a := by omega
        simp only [frontFn, if_neg h0, if_pos hodd, hhalf, show ¬a≤x-3*a by omega, if_false]
        omega
      · refine ⟨2*(x-3*a-1)+1, by omega, ?_⟩
        have h0 : ¬2*(x-3*a-1)+1=0 := by omega
        have hodd : (2*(x-3*a-1)+1)%2=1 := by omega
        have hhalf : (2*(x-3*a-1)+1)/2=x-3*a-1 := by omega
        simp only [frontFn, if_neg h0, if_pos hodd, hhalf, show a≤x-3*a-1 by omega, if_true]
        omega

theorem fullFn_vb {a d i : Nat} (w : Witness a d) (ha : 3≤a) (hi : i<6*a) :
    fullFn a w.f i<6*a := by
  by_cases hh : i<4*a-2
  · rw [fullFn_front w ha (by omega)]
    exact front_bound ha hh
  · have hs := w.shape (i-(4*a-2)) (by omega)
    simp only [fullFn, if_neg hh]
    unfold Shape at hs
    omega

theorem fullFn_vi {a d i j : Nat} (w : Witness a d) (ha : 3≤a)
    (hi : i<6*a) (hj : j<6*a) (hij : fullFn a w.f i=fullFn a w.f j) : i=j := by
  by_cases hif : i<4*a-2 <;> by_cases hjf : j<4*a-2
  · rw [fullFn_front w ha (by omega), fullFn_front w ha (by omega)] at hij
    exact front_injective ha hif hjf hij
  · have hs := w.shape (j-(4*a-2)) (by omega)
    simp only [fullFn, if_pos hif, if_neg hjf] at hij
    exact False.elim (front_disjoint ha hif hs hij)
  · have hs := w.shape (i-(4*a-2)) (by omega)
    simp only [fullFn, if_neg hif, if_pos hjf] at hij
    exact False.elim (front_disjoint ha hjf hs hij.symm)
  · simp only [fullFn, if_neg hif, if_neg hjf] at hij
    have h := w.vi (i-(4*a-2)) (j-(4*a-2)) (by omega) (by omega) hij
    omega

theorem fullFn_vs {a d x : Nat} (w : Witness a d) (ha : 3≤a) (hx : x<6*a) :
    ∃ i, i<6*a ∧ fullFn a w.f i=x := by
  by_cases hs : Shape a x
  · obtain ⟨i, hi, hix⟩ := w.vs x hs
    exact ⟨4*a-2+i, by omega, (fullFn_tail w).trans hix⟩
  · obtain ⟨i, hi, hix⟩ := front_surjective ha hx hs
    exact ⟨i, by omega, (fullFn_front w ha (by omega)).trans hix⟩

def frontEdge (a e : Nat) : Nat := if e=0 then 2*a else if e<2*a then e else e+1

theorem front_delta {a e : Nat} (ha : 3≤a) (he : e<4*a-2) :
    pathDelta (frontFn a) e=frontEdge a e := by
  by_cases hz : e=0
  · subst e
    simp [pathDelta, frontFn, frontEdge, adiff, show ¬a≤0 by omega]
    omega
  · have hz' : e+1≠0 := by omega
    simp only [pathDelta, frontFn, if_neg hz, if_neg hz', frontEdge]
    by_cases heven : e%2=0
    · have hodd : (e+1)%2=1 := by omega
      rw [if_neg (by omega : ¬e%2=1), if_pos hodd]
      unfold adiff
      split <;> (try split) <;> omega
    · have hodd : e%2=1 := by omega
      have heven' : ¬(e+1)%2=1 := by omega
      rw [if_pos hodd, if_neg heven']
      unfold adiff
      split <;> (try split) <;> omega

theorem frontEdge_bound {a e : Nat} (ha : 3≤a) (he : e<4*a-2) :
    1≤frontEdge a e ∧ frontEdge a e<4*a-1 := by
  unfold frontEdge
  split <;> (try split) <;> omega

theorem frontEdge_injective {a e j : Nat} (_ha : 3≤a)
    (_he : e<4*a-2) (_hj : j<4*a-2) (hij : frontEdge a e=frontEdge a j) : e=j := by
  unfold frontEdge at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;> (try split at hij) <;> omega

theorem frontEdge_surjective {a y : Nat} (ha : 3≤a) (hy₀ : 1≤y) (hy₁ : y<4*a-1) :
    ∃ e, e<4*a-2 ∧ frontEdge a e=y := by
  by_cases heq : y=2*a
  · exact ⟨0, by omega, by simp [frontEdge, heq]⟩
  · by_cases hlo : y<2*a
    · exact ⟨y, by omega, by simp [frontEdge, show y≠0 by omega, hlo]⟩
    · refine ⟨y-1, by omega, ?_⟩
      simp only [frontEdge, show ¬y-1=0 by omega, if_false,
        show ¬y-1<2*a by omega]
      omega

theorem full_delta_front {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<4*a-2) :
    pathDelta (fullFn a w.f) e=frontEdge a e := by
  unfold pathDelta
  rw [fullFn_front w ha (by omega), fullFn_front w ha (by omega)]
  exact front_delta ha he

theorem full_delta_tail {a d e : Nat} (w : Witness a d) :
    pathDelta (fullFn a w.f) (4*a-2+e)=pathDelta w.f e := by
  unfold pathDelta
  rw [show 4*a-2+e+1=4*a-2+(e+1) by omega, fullFn_tail, fullFn_tail]

theorem fullFn_eb {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<6*a-1) :
    1≤pathDelta (fullFn a w.f) e ∧ pathDelta (fullFn a w.f) e<6*a := by
  by_cases hf : e<4*a-2
  · rw [full_delta_front w ha hf]
    have := frontEdge_bound ha hf
    omega
  · rw [show e=4*a-2+(e-(4*a-2)) by omega, full_delta_tail]
    have := w.db (e-(4*a-2)) (by omega)
    omega

theorem fullFn_ei {a d e j : Nat} (w : Witness a d) (ha : 3≤a)
    (he : e<6*a-1) (hj : j<6*a-1)
    (hij : pathDelta (fullFn a w.f) e=pathDelta (fullFn a w.f) j) : e=j := by
  by_cases hef : e<4*a-2 <;> by_cases hjf : j<4*a-2
  · rw [full_delta_front w ha hef, full_delta_front w ha hjf] at hij
    exact frontEdge_injective ha hef hjf hij
  · have hfb := frontEdge_bound ha hef
    have htb := w.db (j-(4*a-2)) (by omega)
    rw [full_delta_front w ha hef,
      show j=4*a-2+(j-(4*a-2)) by omega, full_delta_tail] at hij
    omega
  · have hfb := frontEdge_bound ha hjf
    have htb := w.db (e-(4*a-2)) (by omega)
    rw [full_delta_front w ha hjf,
      show e=4*a-2+(e-(4*a-2)) by omega, full_delta_tail] at hij
    omega
  · rw [show e=4*a-2+(e-(4*a-2)) by omega, full_delta_tail,
      show j=4*a-2+(j-(4*a-2)) by omega, full_delta_tail] at hij
    have h := w.di (e-(4*a-2)) (j-(4*a-2)) (by omega) (by omega) hij
    omega

theorem fullFn_es {a d y : Nat} (w : Witness a d) (ha : 3≤a)
    (hy₀ : 1≤y) (hy₁ : y<6*a) :
    ∃ e, e<6*a-1 ∧ pathDelta (fullFn a w.f) e=y := by
  by_cases hf : y<4*a-1
  · obtain ⟨e, he, hey⟩ := frontEdge_surjective ha hy₀ hf
    exact ⟨e, by omega, (full_delta_front w ha he).trans hey⟩
  · obtain ⟨e, he, hey⟩ := w.ds y (by omega) hy₁
    exact ⟨4*a-2+e, by omega, (full_delta_tail w).trans hey⟩

theorem frontFn_low {a i : Nat} (ha : 3≤a) (_hi : i≤4*a-2) (hmod : i%2=0) :
    frontFn a i≤3*a-1 := by
  unfold frontFn
  split
  · omega
  · rw [if_neg (by omega : ¬i%2=1)]
    omega

theorem frontFn_high {a i : Nat} (ha : 3≤a) (_hi : i≤4*a-2) (hmod : i%2=1) :
    3*a-1<frontFn a i := by
  simp only [frontFn, if_neg (by omega : i≠0), if_pos hmod]
  split <;> omega

theorem fullFn_cross {a d e : Nat} (w : Witness a d) (ha : 3≤a) (he : e<6*a-1) :
    Crosses (3*a-1) (fullFn a w.f e) (fullFn a w.f (e+1)) := by
  by_cases hf : e<4*a-2
  · rw [fullFn_front w ha (by omega), fullFn_front w ha (by omega)]
    by_cases hm : e%2=0
    · exact Or.inl ⟨frontFn_low ha (by omega) hm, frontFn_high ha (by omega) (by omega)⟩
    · exact Or.inr ⟨frontFn_low ha (by omega) (by omega), frontFn_high ha (by omega) (by omega)⟩
  · have h₀ : fullFn a w.f e=w.f (e-(4*a-2)) := by simp only [fullFn, if_neg hf]
    have h₁ : fullFn a w.f (e+1)=w.f (e-(4*a-2)+1) := by
      simp only [fullFn, if_neg (by omega : ¬e+1<4*a-2), show e+1-(4*a-2)=e-(4*a-2)+1 by omega]
    rw [h₀, h₁]
    exact w.cross (e-(4*a-2)) (by omega)

def fullWitness {a d : Nat} (w : Witness a d) (ha : 3≤a) : BalancedFn (3*a) a where
  f := fullFn a w.f
  vb := by
    intro i hi
    have h := fullFn_vb w ha (i := i) (by omega)
    omega
  vi := fun i j hi hj hij => fullFn_vi w ha (by omega) (by omega) hij
  vs := fun y hy => by
    obtain ⟨i, hi, hiy⟩ := fullFn_vs w ha (x := y) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    have h := fullFn_eb w ha (e := e) (by omega)
    omega
  ei := fun e j he hj hij => fullFn_ei w ha (by omega) (by omega) hij
  es := fun y hy₀ hy₁ => by
    obtain ⟨e, he, hey⟩ := fullFn_es w ha hy₀ (by omega)
    exact ⟨e, by omega, hey⟩
  cross := fun e he => fullFn_cross w ha (by omega)
  first := by rw [fullFn_front w ha (by omega)]; simp [frontFn]
  last := by
    rw [show 2*(3*a)-1=4*a-2+(2*a+1) by omega, fullFn_tail, w.last]
    omega

theorem source_maximum (a d : Nat) (ha : 8≤a) (hd₀ : 3≤d) (hd₁ : d≤7) :
    HasBalancedMaximum (3*a) a (6*a-d-1) := by
  obtain ⟨w⟩ := tail_exists a d ha hd₀ hd₁
  apply balancedMaximum_of_fn (fullWitness w (by omega)) (by omega) (by omega)
  change pathDelta (fullFn a w.f) (6*a-d-1)=2*(3*a)-1
  rw [show 6*a-d-1=4*a-2+(2*a+1-d) by omega, full_delta_tail, w.maximum]
  omega

end Spider.Paths.FixedTail
