import Spider.HoleCracked
import Spider.OddPaths
import Spider.TwoSkips

namespace Spider.Paths

open Subdivision

theorem graceful_getD_bound_all {k l : Nat} {xs : List Nat}
    (hg : Graceful k l xs) (i : Nat) : xs.getD i 0 ≤ k*l := by
  by_cases hi : i ≤ k*l
  · exact graceful_label_bound hg hi
  · have hl := graceful_length hg
    have ho : xs.length ≤ i := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none ho, Option.getD_none]
    omega

def leftOddFn (b c : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i ≤ 2*(2*b+5-2*c) then skipPrefix (6*b+5-2*c) (b+2-c) (b-2) i
  else if i = 2*(2*b+5-2*c)+1 then 6*b+6-2*c
  else if i < 6*b+5-2*c then xs.getD (i-(2*(2*b+5-2*c)+2)) 0+(2*b+5-2*c)+1
  else 5*b+3-c

def leftOddDiff (b c : Nat) (xs : List Nat) (e : Nat) : Nat :=
  if e < 2*(2*b+5-2*c) then skipTwo (6*b+5-2*c) (2*(b+2-c)) (2*(b-2)) e
  else if e = 2*(2*b+5-2*c) then 4*b+1
  else if e = 2*(2*b+5-2*c)+1 then 4*b+8-2*c
  else if e < 6*b+4-2*c then edgeDiff (2*(b+c-4)) xs (e-(2*(2*b+5-2*c)+2))
  else 2*(b+c-4)+1

namespace LeftOdd

variable {b c : Nat} {xs : List Nat}
variable (hc : 4 ≤ c) (hb : 2*c-7 ≤ b) (hb' : c-2 ≤ b)
variable (ho : Odd (b+c-4) (2*c-8) xs)

local notation "K" => 2*b+5-2*c
local notation "N" => b+c-4
local notation "U" => 2*c-8
local notation "Q" => 6*b+6-2*c
local notation "A" => b+2-c
local notation "B" => b-2
local notation "H" => 5*b+6-2*c
local notation "E" => 5*b+3-c
local notation "CF" => leftOddFn b c xs
local notation "CD" => leftOddDiff b c xs

include hc hb hb' in
theorem prefix_region {i : Nat} (hi : i ≤ 2*K) :
    skipPrefix (6*b+5-2*c) A B i ≤ K ∨
      (4*b-1 ≤ skipPrefix (6*b+5-2*c) A B i ∧ skipPrefix (6*b+5-2*c) A B i < Q ∧
        skipPrefix (6*b+5-2*c) A B i ≠ E ∧ skipPrefix (6*b+5-2*c) A B i ≠ H) := by
  have hh := skipPrefix_region (top := 6*b+5-2*c) (a := A) (b := B) (n := K)
    (by omega) (by omega) (by omega) hi
  omega

include hc hb hb' ho in
theorem vertex_bound {i : Nat} (hi : i < Q) : CF i ≤ Q ∧ CF i ≠ H := by
  have hs := graceful_getD_bound_all ho.1 (i-(2*K+2))
  simp only [Nat.one_mul] at hs
  unfold leftOddFn
  split
  · have hh := prefix_region hc hb hb' (by omega)
    omega
  · split <;> (try split) <;> omega

set_option maxHeartbeats 3000000 in
include hc hb hb' ho in
theorem vertex_injective {i j : Nat} (hi : i < Q) (hj : j < Q)
    (he : CF i = CF j) : i=j := by
  have hsi := graceful_getD_bound_all ho.1 (i-(2*K+2))
  have hsj := graceful_getD_bound_all ho.1 (j-(2*K+2))
  simp only [Nat.one_mul] at hsi hsj
  unfold leftOddFn at he
  split at he <;> (try split at he) <;> (try split at he) <;>
    (try split at he) <;> (try split at he) <;> (try split at he)
  all_goals try have hip := prefix_region hc hb hb' (i := i) (by omega)
  all_goals try have hjp := prefix_region hc hb hb' (i := j) (by omega)
  all_goals first
    | exact skipPrefix_injective (top := 6*b+5-2*c) (a := A) (b := B) (n := K) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) he
    | (have hget : xs.getD (i-(2*K+2)) 0 = xs.getD (j-(2*K+2)) 0 := by omega
       have hh := graceful_label_injective ho.1 (i := i-(2*K+2)) (j := j-(2*K+2))
         (by simp; omega) (by simp; omega) hget
       omega)
    | omega

include hc hb hb' ho in
theorem vertex_surjective {y : Nat} (hy : y ≤ Q) (hne : y ≠ H) :
    ∃ i, i < Q ∧ CF i=y := by
  by_cases htop : y=Q
  · refine ⟨2*K+1, by omega, ?_⟩
    have hp : ¬ 2*K+1 ≤ 2*K := by omega
    simp only [leftOddFn, if_neg hp, if_true]
    omega
  by_cases hend : y=E
  · refine ⟨Q-1, by omega, ?_⟩
    have h1 : ¬ Q-1 ≤ 2*K := by omega
    have h2 : Q-1 ≠ 2*K+1 := by omega
    have h3 : ¬ Q-1 < 6*b+5-2*c := by omega
    simp only [leftOddFn, if_neg h1, if_neg h2, if_neg h3]
    omega
  by_cases hmid : K+1 ≤ y ∧ y ≤ 4*b-2
  · obtain ⟨j, hj, hjy⟩ := graceful_label_coverage ho.1 (x := y-(K+1)) (by simp; omega)
    simp only [Nat.one_mul] at hj
    refine ⟨j+(2*K+2), by omega, ?_⟩
    have h1 : ¬ j+(2*K+2) ≤ 2*K := by omega
    have h2 : j+(2*K+2) ≠ 2*K+1 := by omega
    have h3 : j+(2*K+2) < 6*b+5-2*c := by omega
    have h4 : j+(2*K+2)-(2*K+2)=j := by omega
    simp only [leftOddFn, if_neg h1, if_neg h2, if_pos h3, h4, hjy]
    omega
  · obtain ⟨i, hi, hiy⟩ := skipPrefix_surjective (top := 6*b+5-2*c) (a := A) (b := B) (n := K)
      (by omega) (by omega) (by omega) (y := y) (by omega)
    exact ⟨i, by omega, by simp only [leftOddFn, if_pos hi, hiy]⟩

include hc hb hb' in
theorem prefix_difference {e : Nat} (he : e < 2*K) :
    adiff (CF e) (CF (e+1)) = skipTwo (6*b+5-2*c) (2*A) (2*B) e := by
  have h1 : e ≤ 2*K := by omega
  have h2 : e+1 ≤ 2*K := by omega
  simp only [leftOddFn, if_pos h1, if_pos h2]
  exact skipPrefix_difference (n := K) (by omega) (by omega) (by omega) he

include hc hb hb' in
theorem prefix_end : CF (2*K)=K := by
  simp only [leftOddFn, Nat.le_refl, if_true]
  simp [skipPrefix]

include hc hb hb' in
theorem top_value : CF (2*K+1)=Q := by
  have h1 : ¬ 2*K+1 ≤ 2*K := by omega
  simp only [leftOddFn, if_neg h1, if_true]

include hc hb hb' ho in
theorem middle_first : CF (2*K+2)=2*b-2 := by
  have h1 : ¬ 2*K+2 ≤ 2*K := by omega
  have h2 : 2*K+2 ≠ 2*K+1 := by omega
  have h3 : 2*K+2 < 6*b+5-2*c := by omega
  simp only [leftOddFn, if_neg h1, if_neg h2, if_pos h3, Nat.sub_self, ho.2.2.1]
  omega

include hc hb hb' ho in
theorem middle_last : CF (Q-2)=3*b+10-3*c := by
  have h1 : ¬ Q-2 ≤ 2*K := by omega
  have h2 : Q-2 ≠ 2*K+1 := by omega
  have h3 : Q-2 < 6*b+5-2*c := by omega
  have h4 : Q-2-(2*K+2)=2*N := by omega
  simp only [leftOddFn, if_neg h1, if_neg h2, if_pos h3, h4, ho.2.2.2]
  omega

include hc hb hb' in
theorem end_value : CF (Q-1)=E := by
  have h1 : ¬ Q-1 ≤ 2*K := by omega
  have h2 : Q-1 ≠ 2*K+1 := by omega
  have h3 : ¬ Q-1 < 6*b+5-2*c := by omega
  simp only [leftOddFn, if_neg h1, if_neg h2, if_neg h3]

include hc hb hb' in
theorem middle_difference {e : Nat} (he : 2*K+2 ≤ e) (heq : e < Q-2) :
    adiff (CF e) (CF (e+1)) = edgeDiff (2*N) xs (e-(2*K+2)) := by
  have h1 : ¬ e ≤ 2*K := by omega
  have h2 : e ≠ 2*K+1 := by omega
  have h3 : e < 6*b+5-2*c := by omega
  have h4 : ¬ e+1 ≤ 2*K := by omega
  have h5 : e+1 ≠ 2*K+1 := by omega
  have h6 : e+1 < 6*b+5-2*c := by omega
  have hi : e-(2*K+2) < 2*N := by omega
  have hs : e+1-(2*K+2) = e-(2*K+2)+1 := by omega
  simp only [leftOddFn, if_neg h1, if_neg h2, if_pos h3,
    if_neg h4, if_neg h5, if_pos h6, hs]
  rw [path_edge xs hi]
  rw [adiff_add, adiff_add]

include hc hb hb' ho in
theorem difference {e : Nat} (he : e < Q-1) : adiff (CF e) (CF (e+1)) = CD e := by
  by_cases hpre : e < 2*K
  · simp only [leftOddDiff, if_pos hpre]
    exact prefix_difference hc hb hb' hpre
  by_cases h1 : e=2*K
  · have hp : e+1=2*K+1 := by omega
    rw [hp, h1, prefix_end hc hb hb', top_value hc hb hb']
    simp only [leftOddDiff, Nat.lt_irrefl, if_false, if_true]
    unfold adiff
    omega
  by_cases h2 : e=2*K+1
  · have hp : e+1=2*K+2 := by omega
    rw [hp, h2, top_value hc hb hb', middle_first hc hb hb' ho]
    have h3 : ¬ 2*K+1 < 2*K := by omega
    have h4 : 2*K+1 ≠ 2*K := by omega
    simp only [leftOddDiff, if_neg h3, if_neg h4, if_true]
    unfold adiff
    omega
  by_cases hmid : e < Q-2
  · have hh : e < 6*b+4-2*c := by omega
    simp only [leftOddDiff, if_neg hpre, if_neg h1, if_neg h2, if_pos hh]
    exact middle_difference hc hb hb' (by omega) hmid
  · have hm : e=Q-2 := by omega
    have hp : e+1=Q-1 := by omega
    have hh : ¬ e < 6*b+4-2*c := by omega
    simp only [leftOddDiff, if_neg hpre, if_neg h1, if_neg h2, if_neg hh]
    rw [hp, hm, middle_last hc hb hb' ho, end_value hc hb hb']
    unfold adiff
    omega

include hc hb hb' in
theorem prefix_diff_region {e : Nat} (he : e < 2*K) :
    2*N+2 ≤ skipTwo (6*b+5-2*c) (2*A) (2*B) e ∧
      skipTwo (6*b+5-2*c) (2*A) (2*B) e ≤ Q-1 ∧
      skipTwo (6*b+5-2*c) (2*A) (2*B) e ≠ 4*b+1 ∧
      skipTwo (6*b+5-2*c) (2*A) (2*B) e ≠ 4*b+8-2*c := by
  have hh := skipTwo_bound (top := 6*b+5-2*c) (a := 2*A) (b := 2*B) (n := 2*K)
    (by omega) (by omega) (by omega) he
  omega

include hc hb hb' ho in
theorem diff_bound {e : Nat} (he : e < Q-1) : 1 ≤ CD e ∧ CD e ≤ Q-1 := by
  unfold leftOddDiff
  split
  · have hh := prefix_diff_region hc hb hb' (by omega)
    omega
  · split <;> (try split) <;> (try split)
    all_goals first
      | omega
      | (have hs := graceful_edge_bound ho.1 (e := e-(2*K+2)) (by simp; omega)
         simp only [Nat.one_mul] at hs
         omega)

include hc hb hb' ho in
theorem diff_injective {e d : Nat} (he : e < Q-1) (hd : d < Q-1)
    (hed : CD e=CD d) : e=d := by
  unfold leftOddDiff at hed
  split at hed <;> (try split at hed) <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed) <;> (try split at hed)
  all_goals try have hepre := prefix_diff_region hc hb hb' (e := e) (by omega)
  all_goals try have hdpre := prefix_diff_region hc hb hb' (e := d) (by omega)
  all_goals try have hesrc := graceful_edge_bound ho.1 (e := e-(2*K+2)) (by simp; omega)
  all_goals try have hdsrc := graceful_edge_bound ho.1 (e := d-(2*K+2)) (by simp; omega)
  all_goals first
    | exact skipTwo_injective (top := 6*b+5-2*c) (a := 2*A) (b := 2*B) (n := 2*K) (i := e) (j := d) (by omega) (by omega) (by omega) (by omega) (by omega) hed
    | (have hh := graceful_edge_injective ho.1 (e := e-(2*K+2)) (d := d-(2*K+2))
         (by simp; omega) (by simp; omega) hed
       omega)
    | omega

include hc hb hb' ho in
theorem diff_surjective {y : Nat} (hy : 1 ≤ y) (hyq : y ≤ Q-1) :
    ∃ e, e < Q-1 ∧ CD e=y := by
  by_cases h1 : y=4*b+1
  · refine ⟨2*K, by omega, ?_⟩
    simp only [leftOddDiff, Nat.lt_irrefl, if_false, if_true]
    omega
  by_cases h2 : y=4*b+8-2*c
  · refine ⟨2*K+1, by omega, ?_⟩
    have hh : ¬ 2*K+1 < 2*K := by omega
    have hh' : 2*K+1 ≠ 2*K := by omega
    simp only [leftOddDiff, if_neg hh, if_neg hh', if_true]
    omega
  by_cases h3 : y=2*N+1
  · refine ⟨Q-2, by omega, ?_⟩
    have ha : ¬ Q-2 < 2*K := by omega
    have hb : Q-2 ≠ 2*K := by omega
    have hd : Q-2 ≠ 2*K+1 := by omega
    have he : ¬ Q-2 < 6*b+4-2*c := by omega
    simp only [leftOddDiff, if_neg ha, if_neg hb, if_neg hd, if_neg he]
    omega
  by_cases hlow : y ≤ 2*N
  · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage ho.1 hy (by simpa using hlow)
    simp only [Nat.one_mul] at hd
    refine ⟨d+(2*K+2), by omega, ?_⟩
    have ha : ¬ d+(2*K+2) < 2*K := by omega
    have hb : d+(2*K+2) ≠ 2*K := by omega
    have hc : d+(2*K+2) ≠ 2*K+1 := by omega
    have he : d+(2*K+2) < 6*b+4-2*c := by omega
    have hs : d+(2*K+2)-(2*K+2)=d := by omega
    simp only [leftOddDiff, if_neg ha, if_neg hb, if_neg hc, if_pos he, hs, hdy]
  · obtain ⟨e, he, hey⟩ := skipTwo_surjective (top := 6*b+5-2*c) (a := 2*A) (b := 2*B) (n := 2*K)
      (by omega) (by omega) (by omega) (y := y) (by omega) (by omega) (by omega) (by omega)
    exact ⟨e, by omega, by simp only [leftOddDiff, if_pos he, hey]⟩

include hc hb hb' ho in
theorem alpha {e : Nat} (he : e < Q-1) : Crosses (3*b+3-c-1) (CF e) (CF (e+1)) := by
  by_cases hp : e < 2*K
  · have h1 : e ≤ 2*K := by omega
    have h2 : e+1 ≤ 2*K := by omega
    simp only [leftOddFn, if_pos h1, if_pos h2]
    have heq : e%2=0 ∨ (e+1)%2=0 := by omega
    rcases heq with hq | hq
    · have hn : (e+1)%2≠0 := by omega
      have hh := skipTwo_bound (top := 6*b+5-2*c) (a := A) (b := B) (n := K)
        (by omega) (by omega) (by omega) (i := (e+1)/2) (by omega)
      simp only [skipPrefix, if_pos hq, if_neg hn]
      unfold Crosses
      omega
    · have hn : e%2≠0 := by omega
      have hh := skipTwo_bound (top := 6*b+5-2*c) (a := A) (b := B) (n := K)
        (by omega) (by omega) (by omega) (i := e/2) (by omega)
      simp only [skipPrefix, if_pos hq, if_neg hn]
      unfold Crosses
      omega
  by_cases h1 : e=2*K
  · have hh : e+1=2*K+1 := by omega
    rw [hh, h1, prefix_end hc hb hb', top_value hc hb hb']
    unfold Crosses
    omega
  by_cases h2 : e=2*K+1
  · have hh : e+1=2*K+2 := by omega
    rw [hh, h2, top_value hc hb hb', middle_first hc hb hb' ho]
    unfold Crosses
    omega
  by_cases hmid : e < Q-2
  · have h3 : e < 6*b+5-2*c := by omega
    have h4 : ¬ e ≤ 2*K := by omega
    have h5 : e+1 < 6*b+5-2*c := by omega
    have h6 : ¬ e+1 ≤ 2*K := by omega
    have h7 : e+1 ≠ 2*K+1 := by omega
    have hs : e+1-(2*K+2)=e-(2*K+2)+1 := by omega
    have hi : e-(2*K+2)<2*N := by omega
    have hcross := ho.2.1 (e-(2*K+2)) (List.mem_range.mpr (by simpa using hi))
    rw [path_parent hi] at hcross
    simp only [leftOddFn, if_neg h4, if_neg h2, if_pos h3,
      if_neg h6, if_neg h7, if_pos h5, hs]
    unfold Crosses at *
    omega
  · have hm : e=Q-2 := by omega
    have hh : e+1=Q-1 := by omega
    rw [hh, hm, middle_last hc hb hb' ho, end_value hc hb hb']
    unfold Crosses
    omega

include hc hb hb' ho in
theorem cracked : Cracked (3*b+3-c) b 0 CF := by
  have hq : 2*(3*b+3-c)+0=Q := by omega
  have hh : Q-b=H := by omega
  constructor
  · intro i hi
    simpa only [hq, hh] using vertex_bound hc hb hb' ho (i := i) (by omega)
  · intro i j hi hj he
    exact vertex_injective hc hb hb' ho (by omega) (by omega) he
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := vertex_surjective hc hb hb' ho (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    rw [difference hc hb hb' ho (by omega)]
    simpa only [hq] using diff_bound hc hb hb' ho (e := e) (by omega)
  · intro e d he hd hed
    rw [difference hc hb hb' ho (by omega), difference hc hb hb' ho (by omega)] at hed
    exact diff_injective hc hb hb' ho (by omega) (by omega) hed
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := diff_surjective hc hb hb' ho hy (by omega)
    refine ⟨e, by omega, ?_⟩
    rw [difference hc hb hb' ho he, hey]
  · intro e he
    exact alpha hc hb hb' ho (by omega)
  · simp [leftOddFn, skipPrefix]
  · rw [hq, end_value hc hb hb']
    omega

end LeftOdd

theorem hasHole_left_odd_regular (b c : Nat) (hc : 4 ≤ c)
    (hb : 2*c-7 ≤ b) (hb' : c-2 ≤ b) (hne : b ≠ 3*c-12) :
    HasHole (4*b+2-c) (2*b+1) := by
  obtain ⟨xs, ho⟩ := hasOdd (b+c-4) (2*c-8) (by omega) (by omega) (by omega)
  have hw := LeftOdd.cracked hc hb hb' ho
  have hp := crackedToHole_correct (b := b) (r := 3*b+3-c) (δ := 0)
    (by omega) (by omega) (by omega) hw
  have hm : (3*b+3-c)+b-1=4*b+2-c := by omega
  exact ⟨_, by simpa only [hm, Nat.sub_zero] using hp⟩

end Spider.Paths
