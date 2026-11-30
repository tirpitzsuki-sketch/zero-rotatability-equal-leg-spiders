import Spider.HoleCracked

namespace Spider.Paths.HoleCollisionLeft

/-- The exceptional left-band ray, written with `t = c-4 ≥ 1`.
The high prefix omits `13*t-2`; its low prefix omits `4*t-1`.
The omitted low value is the pivot before the final alternating block. -/
def label (t i : Nat) : Nat :=
  if i=0 then 0 else if i<12*t-2 then
    if i%2=1 then 8*t-1+i/2+(if 5*t-1≤i/2 then 1 else 0)
    else 8*t-1-i/2-(if 4*t≤i/2 then 1 else 0)
  else if i=12*t-2 then 4*t-1
  else if i%2=1 then 22*t-3-i/2 else i/2-6*t+1

theorem label_bound {t i : Nat} (ht : 1≤t) (hi : i<16*t-2) :
    label t i≤16*t-2 ∧ label t i≠13*t-2 := by
  unfold label
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem label_injective {t i j : Nat} (ht : 1≤t)
    (hi : i<16*t-2) (hj : j<16*t-2) (hij : label t i=label t j) : i=j := by
  unfold label at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;> omega

theorem label_surjective {t y : Nat} (ht : 1≤t) (hy : y≤16*t-2) (hne : y≠13*t-2) :
    ∃ i, i<16*t-2 ∧ label t i=y := by
  by_cases hz : y=0
  · exact ⟨0, by omega, by simp [label, hz]⟩
  · by_cases hlo : y<2*t
    · refine ⟨12*t+2*(y-1), by omega, ?_⟩
      unfold label
      split <;> (try split) <;> (try split) <;> (try split) <;>
        (try split) <;> (try split) <;> omega
    · by_cases hp : y=4*t-1
      · refine ⟨12*t-2, by omega, ?_⟩
        simp only [label, show ¬12*t-2=0 by omega, if_false, Nat.lt_irrefl, if_true]
        exact hp.symm
      · by_cases hlow : y<8*t-1
        · by_cases hpre : 4*t≤y
          · refine ⟨2*(8*t-1-y), by omega, ?_⟩
            unfold label
            split <;> (try split) <;> (try split) <;> (try split) <;>
              (try split) <;> (try split) <;> omega
          · refine ⟨2*(8*t-2-y), by omega, ?_⟩
            unfold label
            split <;> (try split) <;> (try split) <;> (try split) <;>
              (try split) <;> (try split) <;> omega
        · by_cases hhigh : y<14*t-1
          · by_cases hpre : y<13*t-2
            · refine ⟨2*(y-(8*t-1))+1, by omega, ?_⟩
              unfold label
              split <;> (try split) <;> (try split) <;> (try split) <;>
                (try split) <;> (try split) <;> omega
            · refine ⟨2*(y-8*t)+1, by omega, ?_⟩
              unfold label
              split <;> (try split) <;> (try split) <;> (try split) <;>
                (try split) <;> (try split) <;> omega
          · refine ⟨2*(22*t-3-y)+1, by omega, ?_⟩
            unfold label
            split <;> (try split) <;> (try split) <;> (try split) <;>
              (try split) <;> (try split) <;> omega

def rank (t e : Nat) : Nat :=
  e+(if 8*t-1≤e then 1 else 0)+(if 10*t-2≤e then 1 else 0)

def difference (t e : Nat) : Nat :=
  if e=0 then 8*t-1 else if e<12*t-3 then rank t e
  else if e=12*t-3 then 10*t-1 else if e=12*t-2 then 12*t-1 else 28*t-4-e

theorem label_before_pivot {t : Nat} (ht : 1≤t) : label t (12*t-3)=14*t-2 := by
  simp only [label, if_neg (by omega : ¬12*t-3=0),
    if_pos (by omega : 12*t-3<12*t-2), if_pos (by omega : (12*t-3)%2=1),
    show (12*t-3)/2=6*t-2 by omega, if_pos (by omega : 5*t-1≤6*t-2)]
  omega

theorem label_pivot {t : Nat} (ht : 1≤t) : label t (12*t-2)=4*t-1 := by
  simp only [label, if_neg (by omega : ¬12*t-2=0), Nat.lt_irrefl, if_false, if_true]

theorem label_after_pivot {t : Nat} (ht : 1≤t) : label t (12*t-1)=16*t-2 := by
  simp only [label, if_neg (by omega : ¬12*t-1=0), if_neg (by omega : ¬12*t-1<12*t-2),
    if_neg (by omega : ¬12*t-1=12*t-2), if_pos (by omega : (12*t-1)%2=1),
    show (12*t-1)/2=6*t-1 by omega]
  omega

set_option maxHeartbeats 600000 in
theorem label_difference {t e : Nat} (ht : 1≤t) (he : e<16*t-3) :
    adiff (label t e) (label t (e+1))=difference t e := by
  by_cases hz : e=0
  · subst e
    simp only [label, if_true, show ¬0+1=0 by decide, if_false,
      show 0+1<12*t-2 by omega, show (0+1)%2=1 by decide,
      show (0+1)/2=0 by decide, show ¬5*t-1≤0 by omega,
      difference, Nat.add_zero, adiff, Nat.zero_sub, Nat.sub_zero, Nat.zero_add]
  · by_cases hp : e<12*t-3
    · have he' : e+1<12*t-2 := by omega
      simp only [label, if_neg hz, show e+1≠0 by omega, if_false,
        show e<12*t-2 by omega, if_true, he', difference, if_pos hp]
      by_cases hm : e%2=1
      · rw [if_pos hm, if_neg (by omega : ¬(e+1)%2=1)]
        unfold rank adiff
        split <;> split <;> (try split) <;> (try split) <;> omega
      · rw [if_neg hm, if_pos (by omega : (e+1)%2=1)]
        unfold rank adiff
        split <;> split <;> (try split) <;> (try split) <;> omega
    · by_cases hb : e=12*t-3
      · subst e
        rw [label_before_pivot ht, show 12*t-3+1=12*t-2 by omega, label_pivot ht]
        simp only [difference, if_neg hz, if_neg hp, if_true, adiff]
        omega
      · by_cases hpiv : e=12*t-2
        · subst e
          rw [label_pivot ht, show 12*t-2+1=12*t-1 by omega, label_after_pivot ht]
          simp only [difference, if_neg hz, if_neg hp, if_neg hb, if_true, adiff]
          omega
        · unfold label difference
          simp only [if_neg hz, if_neg hp, if_neg hb, if_neg hpiv,
            if_neg (by omega : ¬e<12*t-2), if_neg (by omega : e+1≠0),
            if_neg (by omega : ¬e+1<12*t-2), if_neg (by omega : e+1≠12*t-2)]
          unfold adiff
          split <;> split <;> omega

theorem rank_bound {t e : Nat} (ht : 1≤t) (he₀ : 1≤e) (he₁ : e<12*t-3) :
    1≤rank t e ∧ rank t e<12*t-1 ∧ rank t e≠8*t-1 ∧ rank t e≠10*t-1 := by
  unfold rank
  split <;> split <;> omega

theorem rank_injective {t e j : Nat} (hij : rank t e=rank t j) : e=j := by
  unfold rank at hij
  split at hij <;> split at hij <;> split at hij <;> split at hij <;> omega

theorem rank_surjective {t y : Nat} (ht : 1≤t) (hy₀ : 1≤y) (hy₁ : y<12*t-1)
    (hne₀ : y≠8*t-1) (hne₁ : y≠10*t-1) :
    ∃ e, 1≤e ∧ e<12*t-3 ∧ rank t e=y := by
  by_cases h₀ : y<8*t-1
  · refine ⟨y, by omega, by omega, ?_⟩
    unfold rank
    split <;> split <;> omega
  · by_cases h₁ : y<10*t-1
    · refine ⟨y-1, by omega, by omega, ?_⟩
      unfold rank
      split <;> split <;> omega
    · refine ⟨y-2, by omega, by omega, ?_⟩
      unfold rank
      split <;> split <;> omega

theorem difference_bound {t e : Nat} (ht : 1≤t) (he : e<16*t-3) :
    1≤difference t e ∧ difference t e≤16*t-3 := by
  unfold difference
  split
  · omega
  · split
    · have := rank_bound ht (e := e) (by omega) (by assumption)
      omega
    · split <;> (try split) <;> omega

theorem difference_injective {t e j : Nat} (ht : 1≤t)
    (he : e<16*t-3) (hj : j<16*t-3) (hij : difference t e=difference t j) : e=j := by
  unfold difference rank at hij
  split at hij <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;>
    (try split at hij) <;> (try split at hij) <;> (try split at hij) <;> omega

theorem difference_surjective {t y : Nat} (ht : 1≤t) (hy₀ : 1≤y) (hy₁ : y≤16*t-3) :
    ∃ e, e<16*t-3 ∧ difference t e=y := by
  by_cases h₀ : y=8*t-1
  · exact ⟨0, by omega, by simp [difference, h₀]⟩
  · by_cases h₁ : y=10*t-1
    · refine ⟨12*t-3, by omega, ?_⟩
      simp only [difference, show ¬12*t-3=0 by omega, if_false, Nat.lt_irrefl, if_true]
      exact h₁.symm
    · by_cases h₂ : y=12*t-1
      · refine ⟨12*t-2, by omega, ?_⟩
        simp only [difference, show ¬12*t-2=0 by omega, if_false,
          show ¬12*t-2<12*t-3 by omega, show ¬12*t-2=12*t-3 by omega, if_true]
        exact h₂.symm
      · by_cases hl : y<12*t-1
        · obtain ⟨e, he₀, he₁, hey⟩ := rank_surjective ht hy₀ hl h₀ h₁
          refine ⟨e, by omega, ?_⟩
          simp only [difference, if_neg (by omega : e≠0), if_pos he₁]
          exact hey
        · refine ⟨28*t-4-y, by omega, ?_⟩
          unfold difference
          split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem label_low {t i : Nat} (ht : 1≤t) (hi : i<16*t-2) (hm : i%2=0) :
    label t i≤8*t-2 := by
  unfold label
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem label_high {t i : Nat} (ht : 1≤t) (hi : i<16*t-2) (hm : i%2=1) :
    8*t-2<label t i := by
  unfold label
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem label_crosses {t e : Nat} (ht : 1≤t) (he : e<16*t-3) :
    Crosses (8*t-2) (label t e) (label t (e+1)) := by
  by_cases hm : e%2=0
  · exact Or.inl ⟨label_low ht (by omega) hm, label_high ht (by omega) (by omega)⟩
  · exact Or.inr ⟨label_low ht (by omega) (by omega), label_high ht (by omega) (by omega)⟩

theorem cracked (t : Nat) (ht : 1≤t) : Cracked (8*t-1) (3*t) 0 (label t) where
  vb := by
    intro i hi
    have h := label_bound ht (i := i) (by omega)
    omega
  vi := fun i j hi hj hij => label_injective ht (by omega) (by omega) hij
  vs := by
    intro y hy hne
    obtain ⟨i, hi, hiy⟩ := label_surjective ht (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    rw [label_difference ht (by omega)]
    have h := difference_bound ht (e := e) (by omega)
    omega
  ei := by
    intro e j he hj hij
    rw [label_difference ht (by omega), label_difference ht (by omega)] at hij
    exact difference_injective ht (by omega) (by omega) hij
  es := by
    intro y hy₀ hy₁
    obtain ⟨e, he, hey⟩ := difference_surjective ht hy₀ (by omega)
    exact ⟨e, by omega, (label_difference ht he).trans hey⟩
  cross := by
    intro e he
    have h := label_crosses ht (e := e) (by omega)
    simpa only [show 8*t-1-1=8*t-2 by omega] using h
  first := by simp [label]
  last := by
    have hi : 2*(8*t-1)+0-1=16*t-3 := by omega
    rw [hi]
    unfold label
    split <;> (try split) <;> (try split) <;> (try split) <;>
      (try split) <;> (try split) <;> omega

theorem hasHole (t : Nat) (ht : 1≤t) : HasHole (11*t-2) (6*t+1) := by
  have h := crackedToHole_correct (b := 3*t) (r := 8*t-1) (δ := 0)
    (by omega) (by decide) (by omega) (cracked t ht)
  rw [show 8*t-1+3*t-1=11*t-2 by omega, show 2*(3*t)+1-0=6*t+1 by omega] at h
  exact ⟨_, h⟩

end Spider.Paths.HoleCollisionLeft
