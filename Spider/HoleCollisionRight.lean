import Spider.HoleCracked
import Spider.BalancedOps

namespace Spider.Paths.HoleCollisionRight

def Region (t x : Nat) : Prop :=
  x=0 ∨ (3*t+1≤x ∧ x≤10*t) ∨ (10*t+1≤x ∧ x≤17*t+1 ∧ x≠16*t+1)

def pref (t i : Nat) : Nat :=
  if i=0 then 0 else if i=14*t then 5*t
  else if i%2=1 then 10*t+1+i/2+(if 6*t≤i/2 then 1 else 0)
  else 10*t+1-i/2-(if 5*t+1≤i/2 then 1 else 0)

theorem pref_region {t i : Nat} (ht : 1≤t) (hi : i≤14*t) : Region t (pref t i) := by
  unfold pref Region
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem pref_injective {t i j : Nat} (ht : 1≤t) (hi : i≤14*t) (hj : j≤14*t)
    (hij : pref t i=pref t j) : i=j := by
  unfold pref at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> omega

theorem pref_surjective {t y : Nat} (ht : 1≤t) (hy : Region t y) :
    ∃ i, i≤14*t ∧ pref t i=y := by
  rcases hy with hz | hlo | hhi
  · exact ⟨0, by omega, by simp [pref, hz]⟩
  · by_cases hp : y=5*t
    · refine ⟨14*t, by omega, ?_⟩
      simp only [pref, if_neg (by omega : ¬14*t=0), if_true]
      exact hp.symm
    · by_cases hlarge : 5*t<y
      · refine ⟨2*(10*t+1-y), by omega, ?_⟩
        unfold pref
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*(10*t-y), by omega, ?_⟩
        unfold pref
        split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · by_cases hsmall : y<16*t+1
    · refine ⟨2*(y-(10*t+1))+1, by omega, ?_⟩
      unfold pref
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    · refine ⟨2*(y-(10*t+2))+1, by omega, ?_⟩
      unfold pref
      split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem pref_pivot {t : Nat} (ht : 1≤t) : pref t (14*t)=5*t := by
  simp only [pref, if_neg (by omega : ¬14*t=0), if_true]

theorem pref_before_pivot {t : Nat} (ht : 1≤t) : pref t (14*t-1)=17*t+1 := by
  simp only [pref, if_neg (by omega : ¬14*t-1=0), if_neg (by omega : ¬14*t-1=14*t),
    if_pos (by omega : (14*t-1)%2=1), show (14*t-1)/2=7*t-1 by omega,
    if_pos (by omega : 6*t≤7*t-1)]
  omega

def rank (t e : Nat) : Nat :=
  e+(if 10*t+1≤e then 1 else 0)+(if 12*t≤e then 1 else 0)

def prefDiff (t e : Nat) : Nat :=
  if e=0 then 10*t+1 else if e<14*t-1 then rank t e else 12*t+1

theorem pref_difference {t e : Nat} (ht : 1≤t) (he : e<14*t) :
    adiff (pref t e) (pref t (e+1))=prefDiff t e := by
  by_cases hz : e=0
  · subst e
    simp only [pref, if_true, show ¬0+1=0 by decide, if_false,
      if_neg (by omega : ¬0+1=14*t),
      show (0+1)/2=0 by decide, if_neg (by omega : ¬6*t≤0), prefDiff,
      Nat.add_zero, adiff, Nat.zero_sub, Nat.sub_zero, Nat.zero_add]
  · by_cases hp : e<14*t-1
    · simp only [pref, if_neg hz, if_neg (by omega : e+1≠0),
        if_neg (by omega : e≠14*t), if_neg (by omega : e+1≠14*t),
        prefDiff, if_pos hp]
      by_cases hm : e%2=1
      · rw [if_pos hm, if_neg (by omega : ¬(e+1)%2=1)]
        unfold rank adiff
        split <;> split <;> (try split) <;> (try split) <;> omega
      · rw [if_neg hm, if_pos (by omega : (e+1)%2=1)]
        unfold rank adiff
        split <;> split <;> (try split) <;> (try split) <;> omega
    · have hlast : e=14*t-1 := by omega
      rw [hlast, pref_before_pivot ht, show 14*t-1+1=14*t by omega, pref_pivot ht]
      simp only [prefDiff, if_neg (by omega : ¬14*t-1=0), Nat.lt_irrefl, if_false, adiff]
      omega

theorem rank_bound {t e : Nat} (ht : 1≤t) (he₀ : 1≤e) (he₁ : e<14*t-1) :
    1≤rank t e ∧ rank t e≤14*t ∧ rank t e≠10*t+1 ∧ rank t e≠12*t+1 := by
  unfold rank
  split <;> split <;> omega

theorem rank_surjective {t y : Nat} (ht : 1≤t) (hy₀ : 1≤y) (hy₁ : y≤14*t)
    (hne₀ : y≠10*t+1) (hne₁ : y≠12*t+1) :
    ∃ e, 1≤e ∧ e<14*t-1 ∧ rank t e=y := by
  by_cases h₀ : y<10*t+1
  · refine ⟨y, by omega, by omega, ?_⟩
    unfold rank
    split <;> split <;> omega
  · by_cases h₁ : y<12*t+1
    · refine ⟨y-1, by omega, by omega, ?_⟩
      unfold rank
      split <;> split <;> omega
    · refine ⟨y-2, by omega, by omega, ?_⟩
      unfold rank
      split <;> split <;> omega

theorem prefDiff_bound {t e : Nat} (ht : 1≤t) (_he : e<14*t) :
    1≤prefDiff t e ∧ prefDiff t e≤14*t := by
  unfold prefDiff
  split
  · omega
  · split
    · have := rank_bound ht (e := e) (by omega) (by assumption)
      omega
    · omega

theorem prefDiff_injective {t e j : Nat} (ht : 1≤t)
    (he : e<14*t) (hj : j<14*t) (hij : prefDiff t e=prefDiff t j) : e=j := by
  unfold prefDiff rank at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> omega

theorem prefDiff_surjective {t y : Nat} (ht : 1≤t) (hy₀ : 1≤y) (hy₁ : y≤14*t) :
    ∃ e, e<14*t ∧ prefDiff t e=y := by
  by_cases h₀ : y=10*t+1
  · exact ⟨0, by omega, by simp [prefDiff, h₀]⟩
  · by_cases h₁ : y=12*t+1
    · refine ⟨14*t-1, by omega, ?_⟩
      simp only [prefDiff, if_neg (by omega : ¬14*t-1=0), Nat.lt_irrefl, if_false]
      exact h₁.symm
    · obtain ⟨e, he₀, he₁, hey⟩ := rank_surjective ht hy₀ hy₁ h₀ h₁
      exact ⟨e, by omega, by simp only [prefDiff, if_neg (by omega : e≠0), if_pos he₁]; exact hey⟩

theorem pref_low {t i : Nat} (ht : 1≤t) (hi : i≤14*t) (hm : i%2=0) : pref t i≤10*t := by
  unfold pref
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem pref_high {t i : Nat} (_ht : 1≤t) (_hi : i≤14*t) (hm : i%2=1) : 10*t<pref t i := by
  unfold pref
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem pref_crosses {t e : Nat} (ht : 1≤t) (he : e<14*t) :
    Crosses (10*t) (pref t e) (pref t (e+1)) := by
  by_cases hm : e%2=0
  · exact Or.inl ⟨pref_low ht (by omega) hm, pref_high ht (by omega) (by omega)⟩
  · exact Or.inr ⟨pref_low ht (by omega) (by omega), pref_high ht (by omega) (by omega)⟩

def embed (t x : Nat) : Nat := raiseHigh (3*t) (14*t+2) x+1

theorem embed_region {t x : Nat} (_ht : 1≤t) (hx : x<6*t) :
    (1≤embed t x ∧ embed t x≤3*t) ∨ (17*t+3≤embed t x ∧ embed t x≤20*t+2) := by
  unfold embed raiseHigh
  split <;> omega

theorem embed_injective {t x y : Nat} (hxy : embed t x=embed t y) : x=y := by
  unfold embed at hxy
  exact raiseHigh_injective (3*t) (14*t+2) x y (by omega)

theorem embed_surjective {t y : Nat} (_ht : 1≤t)
    (hy : (1≤y ∧ y≤3*t) ∨ (17*t+3≤y ∧ y≤20*t+2)) :
    ∃ x, x<6*t ∧ embed t x=y := by
  rcases hy with hlo | hhi
  · refine ⟨y-1, by omega, ?_⟩
    unfold embed raiseHigh
    split <;> omega
  · refine ⟨y-(14*t+3), by omega, ?_⟩
    unfold embed raiseHigh
    split <;> omega

theorem embed_difference {t x y : Nat} (ht : 1≤t) (hc : Crosses (3*t-1) x y) :
    adiff (embed t x) (embed t y)=adiff x y+(14*t+2) := by
  unfold embed
  rw [adiff_add]
  have h := raiseHigh_difference (n := 3*t) (t := 7*t+1) (by omega) hc
  simpa only [show 2*(7*t+1)=14*t+2 by omega] using h

theorem embed_crosses {t x y : Nat} (ht : 1≤t) (hx : x<6*t) (hy : y<6*t)
    (hc : Crosses (3*t-1) x y) : Crosses (10*t) (embed t x) (embed t y) := by
  unfold embed raiseHigh Crosses at *
  rcases hc with h | h <;> split <;> split <;> omega

def label (t : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i≤14*t then pref t i else if i≤20*t then embed t (f (20*t-i)) else 16*t+1

theorem label_pref {t i : Nat} {f : Nat → Nat} (hi : i≤14*t) :
    label t f i=pref t i := by simp only [label, if_pos hi]

theorem label_middle {t i : Nat} {f : Nat → Nat} (hi₀ : 14*t<i) (hi₁ : i≤20*t) :
    label t f i=embed t (f (20*t-i)) := by
  simp only [label, if_neg (by omega : ¬i≤14*t), if_pos hi₁]

theorem label_last (t : Nat) (f : Nat → Nat) : label t f (20*t+1)=16*t+1 := by
  simp only [label, if_neg (by omega : ¬20*t+1≤14*t), if_neg (by omega : ¬20*t+1≤20*t)]

section Construction

variable {t : Nat} (ht : 1≤t) (w : BalancedFn (3*t) (2*t-2))

include ht

theorem middle_region {i : Nat} (hi₀ : 14*t<i) (hi₁ : i≤20*t) :
    (1≤label t w.f i ∧ label t w.f i≤3*t) ∨
      (17*t+3≤label t w.f i ∧ label t w.f i≤20*t+2) := by
  rw [label_middle hi₀ hi₁]
  have h := w.vb (20*t-i) (by omega)
  exact embed_region ht (by omega)

theorem label_bound {i : Nat} (hi : i<20*t+2) :
    label t w.f i≤20*t+2 ∧ label t w.f i≠17*t+2 := by
  by_cases hp : i≤14*t
  · rw [label_pref hp]
    have h := pref_region ht hp
    unfold Region at h
    omega
  · by_cases hm : i≤20*t
    · have h := middle_region ht w (by omega) hm
      omega
    · rw [show i=20*t+1 by omega, label_last]
      omega

theorem label_injective {i j : Nat} (hi : i<20*t+2) (hj : j<20*t+2)
    (hij : label t w.f i=label t w.f j) : i=j := by
  by_cases hip : i≤14*t <;> by_cases hjp : j≤14*t
  · rw [label_pref hip, label_pref hjp] at hij
    exact pref_injective ht hip hjp hij
  · have hr := pref_region ht hip
    rw [label_pref hip] at hij
    unfold Region at hr
    by_cases hjm : j≤20*t
    · have hm := middle_region ht w (by omega) hjm
      omega
    · rw [show j=20*t+1 by omega, label_last] at hij
      omega
  · have hr := pref_region ht hjp
    rw [label_pref hjp] at hij
    unfold Region at hr
    by_cases him : i≤20*t
    · have hm := middle_region ht w (by omega) him
      omega
    · rw [show i=20*t+1 by omega, label_last] at hij
      omega
  · by_cases him : i≤20*t <;> by_cases hjm : j≤20*t
    · rw [label_middle (by omega) him, label_middle (by omega) hjm] at hij
      have h := w.vi (20*t-i) (20*t-j) (by omega) (by omega) (embed_injective hij)
      omega
    · have hm := middle_region ht w (by omega) him
      rw [show j=20*t+1 by omega, label_last] at hij
      omega
    · have hm := middle_region ht w (by omega) hjm
      rw [show i=20*t+1 by omega, label_last] at hij
      omega
    · omega

theorem label_surjective {y : Nat} (hy : y≤20*t+2) (hne : y≠17*t+2) :
    ∃ i, i<20*t+2 ∧ label t w.f i=y := by
  by_cases hr : Region t y
  · obtain ⟨i, hi, hiy⟩ := pref_surjective ht hr
    exact ⟨i, by omega, (label_pref hi).trans hiy⟩
  · by_cases hend : y=16*t+1
    · exact ⟨20*t+1, by omega, (label_last t w.f).trans hend.symm⟩
    · have hreg : (1≤y ∧ y≤3*t) ∨ (17*t+3≤y ∧ y≤20*t+2) := by
        unfold Region at hr
        omega
      obtain ⟨x, hx, hxy⟩ := embed_surjective ht hreg
      obtain ⟨i, hi, hix⟩ := w.vs x (by omega)
      refine ⟨20*t-i, by omega, ?_⟩
      rw [label_middle (by omega) (by omega), show 20*t-(20*t-i)=i by omega, hix]
      exact hxy

theorem delta_pref {e : Nat} (he : e<14*t) :
    pathDelta (label t w.f) e=prefDiff t e := by
  unfold pathDelta
  rw [label_pref (by omega), label_pref (by omega)]
  exact pref_difference ht he

theorem delta_bridge : pathDelta (label t w.f) (14*t)=14*t+1 := by
  have hw : w.f (6*t-1)=5*t-2 := by
    have h := w.last
    simpa only [show 2*(3*t)-1=6*t-1 by omega, show 3*t+(2*t-2)=5*t-2 by omega] using h
  unfold pathDelta
  rw [label_pref (by omega), pref_pivot ht, label_middle (by omega) (by omega),
    show 20*t-(14*t+1)=6*t-1 by omega, hw]
  simp only [embed, raiseHigh, if_neg (by omega : ¬5*t-2<3*t), adiff]
  omega

theorem delta_middle {e : Nat} (he₀ : 14*t<e) (he₁ : e<20*t) :
    pathDelta (label t w.f) e=pathDelta w.f (20*t-e-1)+(14*t+2) := by
  unfold pathDelta
  rw [label_middle he₀ (by omega), label_middle (by omega) (by omega),
    show 20*t-e=(20*t-e-1)+1 by omega, show 20*t-(e+1)=20*t-e-1 by omega, adiff_comm]
  exact embed_difference ht (w.cross (20*t-e-1) (by omega))

theorem delta_last : pathDelta (label t w.f) (20*t)=14*t+2 := by
  unfold pathDelta
  rw [label_middle (by omega) (by omega), Nat.sub_self, w.first, label_last]
  simp only [embed, raiseHigh, if_pos (by omega : 2*t-2<3*t), adiff]
  omega

def difference (t : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  if e<14*t then prefDiff t e else if e=14*t then 14*t+1
  else if e<20*t then pathDelta f (20*t-e-1)+(14*t+2) else 14*t+2

theorem label_difference {e : Nat} (he : e<20*t+1) :
    pathDelta (label t w.f) e=difference t w.f e := by
  unfold difference
  split
  · exact delta_pref ht w (by assumption)
  · split
    · subst e
      exact delta_bridge ht w
    · split
      · exact delta_middle ht w (by omega) (by assumption)
      · rw [show e=20*t by omega]
        exact delta_last ht w

theorem difference_bound {e : Nat} (_he : e<20*t+1) :
    1≤difference t w.f e ∧ difference t w.f e≤20*t+1 := by
  unfold difference
  split
  · have := prefDiff_bound ht (e := e) (by assumption)
    omega
  · split
    · omega
    · split
      · have := w.eb (20*t-e-1) (by omega)
        omega
      · omega

theorem difference_injective {e j : Nat} (he : e<20*t+1) (hj : j<20*t+1)
    (hij : difference t w.f e=difference t w.f j) : e=j := by
  unfold difference at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij)
  all_goals
    first
    | exact prefDiff_injective ht (by assumption) (by assumption) hij
    | have he' := w.eb (20*t-e-1) (by omega)
      have hj' := w.eb (20*t-j-1) (by omega)
      have h := w.ei (20*t-e-1) (20*t-j-1) (by omega) (by omega) (by omega)
      omega
    | have he' := w.eb (20*t-e-1) (by omega)
      have hj' := prefDiff_bound ht (e := j) (by assumption)
      omega
    | have he' := prefDiff_bound ht (e := e) (by assumption)
      have hj' := w.eb (20*t-j-1) (by omega)
      omega
    | have he' := w.eb (20*t-e-1) (by omega)
      omega
    | have hj' := w.eb (20*t-j-1) (by omega)
      omega
    | have he' := prefDiff_bound ht (e := e) (by assumption)
      omega
    | have hj' := prefDiff_bound ht (e := j) (by assumption)
      omega
    | omega

theorem difference_surjective {y : Nat} (hy₀ : 1≤y) (hy₁ : y≤20*t+1) :
    ∃ e, e<20*t+1 ∧ difference t w.f e=y := by
  by_cases hp : y≤14*t
  · obtain ⟨e, he, hey⟩ := prefDiff_surjective ht hy₀ hp
    exact ⟨e, by omega, by simp only [difference, if_pos he]; exact hey⟩
  · by_cases hbridge : y=14*t+1
    · exact ⟨14*t, by omega, by simp only [difference, Nat.lt_irrefl, if_false, if_true]; omega⟩
    · by_cases hend : y=14*t+2
      · refine ⟨20*t, by omega, ?_⟩
        simp only [difference, if_neg (by omega : ¬20*t<14*t), if_neg (by omega : ¬20*t=14*t),
          Nat.lt_irrefl, if_false]
        exact hend.symm
      · obtain ⟨e, he, hey⟩ := w.es (y-(14*t+2)) (by omega) (by omega)
        refine ⟨20*t-e-1, by omega, ?_⟩
        simp only [difference, if_neg (by omega : ¬20*t-e-1<14*t),
          if_neg (by omega : ¬20*t-e-1=14*t), if_pos (by omega : 20*t-e-1<20*t),
          show 20*t-(20*t-e-1)-1=e by omega, hey]
        omega

theorem label_crosses {e : Nat} (he : e<20*t+1) :
    Crosses (10*t) (label t w.f e) (label t w.f (e+1)) := by
  by_cases hp : e<14*t
  · rw [label_pref (by omega), label_pref (by omega)]
    exact pref_crosses ht hp
  · by_cases hb : e=14*t
    · subst e
      have hw : w.f (6*t-1)=5*t-2 := by
        have h := w.last
        simpa only [show 2*(3*t)-1=6*t-1 by omega, show 3*t+(2*t-2)=5*t-2 by omega] using h
      rw [label_pref (by omega), pref_pivot ht, label_middle (by omega) (by omega),
        show 20*t-(14*t+1)=6*t-1 by omega, hw]
      simp only [embed, raiseHigh, if_neg (by omega : ¬5*t-2<3*t), Crosses]
      omega
    · by_cases hm : e<20*t
      · rw [label_middle (by omega) (by omega), label_middle (by omega) (by omega),
          show 20*t-e=(20*t-e-1)+1 by omega, show 20*t-(e+1)=20*t-e-1 by omega]
        have h := embed_crosses ht
          (x := w.f (20*t-e-1)) (y := w.f ((20*t-e-1)+1))
          (by have := w.vb (20*t-e-1) (by omega); omega)
          (by have := w.vb ((20*t-e-1)+1) (by omega); omega)
          (w.cross (20*t-e-1) (by omega))
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rw [show e=20*t by omega, label_middle (by omega) (by omega), Nat.sub_self, w.first, label_last]
        simp only [embed, raiseHigh, if_pos (by omega : 2*t-2<3*t), Crosses]
        omega

theorem cracked : Cracked (10*t+1) (3*t) 0 (label t w.f) where
  vb := by
    intro i hi
    have h := label_bound ht w (i := i) (by omega)
    omega
  vi := fun i j hi hj hij => label_injective ht w (by omega) (by omega) hij
  vs := by
    intro y hy hne
    obtain ⟨i, hi, hiy⟩ := label_surjective ht w (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    change 1≤pathDelta (label t w.f) e ∧ pathDelta (label t w.f) e≤2*(10*t+1)+0-1
    rw [label_difference ht w (by omega)]
    have h := difference_bound ht w (e := e) (by omega)
    omega
  ei := by
    intro e j he hj hij
    change pathDelta (label t w.f) e=pathDelta (label t w.f) j at hij
    rw [label_difference ht w (by omega), label_difference ht w (by omega)] at hij
    exact difference_injective ht w (by omega) (by omega) hij
  es := by
    intro y hy₀ hy₁
    obtain ⟨e, he, hey⟩ := difference_surjective ht w hy₀ (by omega)
    exact ⟨e, by omega, (label_difference ht w he).trans hey⟩
  cross := by
    intro e he
    simpa only [Nat.add_sub_cancel] using label_crosses ht w (e := e) (by omega)
  first := by simp [label, pref]
  last := by
    rw [show 2*(10*t+1)+0-1=20*t+1 by omega, label_last]
    omega

end Construction

theorem hasHole (t : Nat) (ht : 1≤t) : HasHole (13*t) (6*t+1) := by
  obtain ⟨w⟩ := hasBalancedFn (3*t) (2*t-2) (by omega) (by omega)
  have h := crackedToHole_correct (b := 3*t) (r := 10*t+1) (δ := 0)
    (by omega) (by decide) (by omega) (cracked ht w)
  rw [show 10*t+1+3*t-1=13*t by omega, show 2*(3*t)+1-0=6*t+1 by omega] at h
  exact ⟨_, h⟩

end Spider.Paths.HoleCollisionRight
