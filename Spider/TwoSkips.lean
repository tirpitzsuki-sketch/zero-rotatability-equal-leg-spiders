import Spider.Definitions

namespace Spider.Paths

/-- Descending consecutive values with two omitted values.  The cut
positions are measured after previous omissions. -/
def skipTwo (top a b i : Nat) : Nat :=
  if i < a then top-i else if i < b then top-i-1 else top-i-2

theorem skipTwo_bound {top a b n i : Nat} (ht : n+1 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i < n) :
    top-n-1 ≤ skipTwo top a b i ∧ skipTwo top a b i ≤ top ∧
      skipTwo top a b i ≠ top-a ∧ skipTwo top a b i ≠ top-b-1 := by
  unfold skipTwo
  split <;> (try split) <;> omega

theorem skipTwo_injective {top a b n i j : Nat} (ht : n+1 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i < n) (hj : j < n)
    (he : skipTwo top a b i = skipTwo top a b j) : i=j := by
  unfold skipTwo at he
  split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;> omega

theorem skipTwo_surjective {top a b n y : Nat} (ht : n+1 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hlo : top-n-1 ≤ y) (hhi : y ≤ top)
    (ha : y ≠ top-a) (hb : y ≠ top-b-1) :
    ∃ i, i < n ∧ skipTwo top a b i = y := by
  by_cases h1 : top-a < y
  · refine ⟨top-y, by omega, ?_⟩
    unfold skipTwo
    split <;> (try split) <;> omega
  · by_cases h2 : top-b-1 < y
    · refine ⟨top-y-1, by omega, ?_⟩
      unfold skipTwo
      split <;> (try split) <;> omega
    · refine ⟨top-y-2, by omega, ?_⟩
      unfold skipTwo
      split <;> (try split) <;> omega

def skipPrefix (top a b i : Nat) : Nat :=
  if i%2=0 then i/2 else skipTwo top a b (i/2)

theorem skipPrefix_difference {top a b n e : Nat} (ht : 2*n+1 ≤ top)
    (hab : a ≤ b) (hbn : b ≤ n) (he : e < 2*n) :
    adiff (skipPrefix top a b e) (skipPrefix top a b (e+1)) =
      skipTwo top (2*a) (2*b) e := by
  unfold skipPrefix skipTwo adiff
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> omega

theorem skipPrefix_region {top a b n i : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i ≤ 2*n) :
    skipPrefix top a b i ≤ n ∨
      (top-n-1 ≤ skipPrefix top a b i ∧ skipPrefix top a b i ≤ top ∧
        skipPrefix top a b i ≠ top-a ∧ skipPrefix top a b i ≠ top-b-1) := by
  by_cases hp : i%2=0
  · simp only [skipPrefix, if_pos hp]
    omega
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (by omega)
    simp only [skipPrefix, if_neg hp]
    exact Or.inr hh

theorem skipPrefix_injective {top a b n i j : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i ≤ 2*n) (hj : j ≤ 2*n)
    (he : skipPrefix top a b i = skipPrefix top a b j) : i=j := by
  by_cases hp : i%2=0 <;> by_cases hq : j%2=0
  · simp only [skipPrefix, if_pos hp, if_pos hq] at he
    omega
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := j/2) (by omega)
    simp only [skipPrefix, if_pos hp, if_neg hq] at he
    omega
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (by omega)
    simp only [skipPrefix, if_neg hp, if_pos hq] at he
    omega
  · simp only [skipPrefix, if_neg hp, if_neg hq] at he
    have hh := skipTwo_injective (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (j := j/2) (by omega) (by omega) he
    omega

theorem skipPrefix_surjective {top a b n y : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hy : y ≤ n ∨
      (top-n-1 ≤ y ∧ y ≤ top ∧ y ≠ top-a ∧ y ≠ top-b-1)) :
    ∃ i, i ≤ 2*n ∧ skipPrefix top a b i = y := by
  rcases hy with hy | hy
  · refine ⟨2*y, by omega, ?_⟩
    simp [skipPrefix]
  · obtain ⟨j, hj, hjy⟩ := skipTwo_surjective (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    refine ⟨2*j+1, by omega, ?_⟩
    have hp : (2*j+1)%2≠0 := by omega
    have hq : (2*j+1)/2=j := by omega
    simp only [skipPrefix, if_neg hp, hq, hjy]

def skipEvenPrefix (top a b i : Nat) : Nat :=
  if i%2=0 then skipTwo top a b (i/2) else i/2+1

theorem skipEvenPrefix_region {top a b n i : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i < 2*n-1) :
    (1 ≤ skipEvenPrefix top a b i ∧ skipEvenPrefix top a b i < n) ∨
      (top-n-1 ≤ skipEvenPrefix top a b i ∧ skipEvenPrefix top a b i ≤ top ∧
        skipEvenPrefix top a b i ≠ top-a ∧ skipEvenPrefix top a b i ≠ top-b-1) := by
  by_cases hp : i%2=0
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (by omega)
    simp only [skipEvenPrefix, if_pos hp]
    exact Or.inr hh
  · simp only [skipEvenPrefix, if_neg hp]
    omega

theorem skipEvenPrefix_injective {top a b n i j : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hi : i < 2*n-1) (hj : j < 2*n-1)
    (he : skipEvenPrefix top a b i = skipEvenPrefix top a b j) : i=j := by
  by_cases hp : i%2=0 <;> by_cases hq : j%2=0
  · simp only [skipEvenPrefix, if_pos hp, if_pos hq] at he
    have hh := skipTwo_injective (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (j := j/2) (by omega) (by omega) he
    omega
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := i/2) (by omega)
    simp only [skipEvenPrefix, if_pos hp, if_neg hq] at he
    omega
  · have hh := skipTwo_bound (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn (i := j/2) (by omega)
    simp only [skipEvenPrefix, if_neg hp, if_pos hq] at he
    omega
  · simp only [skipEvenPrefix, if_neg hp, if_neg hq] at he
    omega

theorem skipEvenPrefix_surjective {top a b n y : Nat} (ht : 2*n+2 ≤ top) (hab : a ≤ b)
    (hbn : b ≤ n) (hy : (1 ≤ y ∧ y < n) ∨
      (top-n-1 ≤ y ∧ y ≤ top ∧ y ≠ top-a ∧ y ≠ top-b-1)) :
    ∃ i, i < 2*n-1 ∧ skipEvenPrefix top a b i = y := by
  rcases hy with hy | hy
  · refine ⟨2*y-1, by omega, ?_⟩
    have hp : (2*y-1)%2≠0 := by omega
    simp only [skipEvenPrefix, if_neg hp]
    omega
  · obtain ⟨j, hj, hjy⟩ := skipTwo_surjective (top := top) (a := a) (b := b) (n := n)
      (by omega) hab hbn hy.1 hy.2.1 hy.2.2.1 hy.2.2.2
    refine ⟨2*j, by omega, ?_⟩
    simp [skipEvenPrefix, hjy]

theorem skipEvenPrefix_difference {top a b n e : Nat} (ht : 2*n+2 ≤ top)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbn : b < n) (he : e < 2*n-2) :
    adiff (skipEvenPrefix top a b e) (skipEvenPrefix top a b (e+1)) =
      skipTwo (top-1) (2*a-1) (2*b-1) e := by
  unfold skipEvenPrefix skipTwo adiff
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> omega

end Spider.Paths
