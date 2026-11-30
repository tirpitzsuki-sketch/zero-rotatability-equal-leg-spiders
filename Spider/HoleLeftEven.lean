import Spider.HoleNearOdd
import Spider.TwoSkips

namespace Spider.Paths

open Subdivision

def leftEvenFn (b c : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i < 2*(2*b+5-2*c)-1 then skipEvenPrefix (6*b+3-2*c) (b+3-c) (b-1) i
  else if i = 2*(2*b+5-2*c)-1 then 0
  else if i < 6*b+2-2*c then xs.getD (6*b+1-2*c-i) 0+(2*b+5-2*c)
  else 5*b-c

def leftEvenDiff (b c : Nat) (xs : List Nat) (e : Nat) : Nat :=
  if e < 2*(2*b+5-2*c)-2 then skipTwo (6*b+2-2*c) (2*(b+3-c)-1) (2*(b-1)-1) e
  else if e = 2*(2*b+5-2*c)-2 then 4*b-3
  else if e = 2*(2*b+5-2*c)-1 then 4*b+4-2*c
  else if e < 6*b+1-2*c then edgeDiff (2*(b+c-4)-1) xs (6*b-2*c-e)
  else 2*(b+c-4)

namespace LeftEven

variable {b c : Nat} {xs : List Nat}
variable (hc : 4 ≤ c) (hb : 2*c-5 ≤ b)
variable (hs : Balanced (b+c-4) (b+3-c) xs)

local notation "K" => 2*b+5-2*c
local notation "N" => b+c-4
local notation "S" => b+3-c
local notation "Q" => 6*b+3-2*c
local notation "A" => b+3-c
local notation "B" => b-1
local notation "H" => 5*b+3-2*c
local notation "E" => 5*b-c
local notation "CF" => leftEvenFn b c xs
local notation "CD" => leftEvenDiff b c xs

include hc hb in
theorem prefix_region {i : Nat} (hi : i < 2*K-1) :
    (1 ≤ skipEvenPrefix Q A B i ∧ skipEvenPrefix Q A B i < K) ∨
      (4*b-3 ≤ skipEvenPrefix Q A B i ∧ skipEvenPrefix Q A B i ≤ Q ∧
        skipEvenPrefix Q A B i ≠ E ∧ skipEvenPrefix Q A B i ≠ H) := by
  have hh := skipEvenPrefix_region (top := Q) (a := A) (b := B) (n := K)
    (by omega) (by omega) (by omega) hi
  omega

include hc hb hs in
theorem vertex_bound {i : Nat} (hi : i < Q) : CF i ≤ Q ∧ CF i ≠ H := by
  have hsrc := balanced_value_bound_all hs (by omega) (6*b+1-2*c-i)
  unfold leftEvenFn
  split
  · have hh := prefix_region hc hb (by omega)
    omega
  · split <;> (try split) <;> omega

set_option maxHeartbeats 3000000 in
include hc hb hs in
theorem vertex_injective {i j : Nat} (hi : i < Q) (hj : j < Q)
    (he : CF i = CF j) : i=j := by
  have hsi := balanced_value_bound_all hs (by omega) (6*b+1-2*c-i)
  have hsj := balanced_value_bound_all hs (by omega) (6*b+1-2*c-j)
  unfold leftEvenFn at he
  split at he <;> (try split at he) <;> (try split at he) <;>
    (try split at he) <;> (try split at he) <;> (try split at he)
  all_goals try have hip := prefix_region hc hb (i := i) (by omega)
  all_goals try have hjp := prefix_region hc hb (i := j) (by omega)
  all_goals first
    | exact skipEvenPrefix_injective (top := Q) (a := A) (b := B) (n := K) (i := i) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) he
    | (have hget : xs.getD (6*b+1-2*c-i) 0 = xs.getD (6*b+1-2*c-j) 0 := by omega
       have hh := balanced_value_injective hs (i := 6*b+1-2*c-i) (j := 6*b+1-2*c-j)
         (by omega) (by omega) hget
       omega)
    | omega

include hc hb hs in
theorem vertex_surjective {y : Nat} (hy : y ≤ Q) (hne : y ≠ H) :
    ∃ i, i < Q ∧ CF i=y := by
  by_cases hz : y=0
  · refine ⟨2*K-1, by omega, ?_⟩
    simp only [leftEvenFn, Nat.lt_irrefl, if_false, if_true]
    omega
  by_cases hend : y=E
  · refine ⟨Q-1, by omega, ?_⟩
    have h1 : ¬ Q-1 < 2*K-1 := by omega
    have h2 : Q-1 ≠ 2*K-1 := by omega
    have h3 : ¬ Q-1 < 6*b+2-2*c := by omega
    simp only [leftEvenFn, if_neg h1, if_neg h2, if_neg h3]
    omega
  by_cases hmid : K ≤ y ∧ y ≤ 4*b-4
  · obtain ⟨j, hj, hjy⟩ := balanced_value_coverage hs (x := y-K) (by omega)
    refine ⟨Q-2-j, by omega, ?_⟩
    have h1 : ¬ Q-2-j < 2*K-1 := by omega
    have h2 : Q-2-j ≠ 2*K-1 := by omega
    have h3 : Q-2-j < 6*b+2-2*c := by omega
    have h4 : 6*b+1-2*c-(Q-2-j)=j := by omega
    simp only [leftEvenFn, if_neg h1, if_neg h2, if_pos h3, h4, hjy]
    omega
  · obtain ⟨i, hi, hiy⟩ := skipEvenPrefix_surjective (top := Q) (a := A) (b := B) (n := K)
      (by omega) (by omega) (by omega) (y := y) (by omega)
    exact ⟨i, by omega, by simp only [leftEvenFn, if_pos hi, hiy]⟩

include hc hb in
theorem prefix_difference {e : Nat} (he : e < 2*K-2) :
    adiff (CF e) (CF (e+1)) = skipTwo (6*b+2-2*c) (2*A-1) (2*B-1) e := by
  have h1 : e < 2*K-1 := by omega
  have h2 : e+1 < 2*K-1 := by omega
  have ht : Q-1=6*b+2-2*c := by omega
  simp only [leftEvenFn, if_pos h1, if_pos h2]
  have hh := skipEvenPrefix_difference (top := Q) (a := A) (b := B) (n := K)
    (by omega) (by omega) (by omega) (by omega) he
  simpa only [ht] using hh

include hc hb in
theorem prefix_end : CF (2*K-2)=4*b-3 := by
  have hp : 2*K-2 < 2*K-1 := by omega
  simp only [leftEvenFn, if_pos hp]
  unfold skipEvenPrefix skipTwo
  split <;> (try split) <;> (try split) <;> omega

include hc hb in
theorem zero_value : CF (2*K-1)=0 := by
  simp only [leftEvenFn, Nat.lt_irrefl, if_false, if_true]

include hc hb hs in
theorem middle_first : CF (2*K)=4*b+4-2*c := by
  have h1 : ¬ 2*K < 2*K-1 := by omega
  have h2 : 2*K ≠ 2*K-1 := by omega
  have h3 : 2*K < 6*b+2-2*c := by omega
  have h4 : 6*b+1-2*c-2*K=2*N-1 := by omega
  simp only [leftEvenFn, if_neg h1, if_neg h2, if_pos h3, h4, hs.2.2.2]
  omega

include hc hb hs in
theorem middle_last : CF (Q-2)=3*b+8-3*c := by
  have h1 : ¬ Q-2 < 2*K-1 := by omega
  have h2 : Q-2 ≠ 2*K-1 := by omega
  have h3 : Q-2 < 6*b+2-2*c := by omega
  have h4 : 6*b+1-2*c-(Q-2)=0 := by omega
  simp only [leftEvenFn, if_neg h1, if_neg h2, if_pos h3, h4, hs.2.2.1]
  omega

include hc hb in
theorem end_value : CF (Q-1)=E := by
  have h1 : ¬ Q-1 < 2*K-1 := by omega
  have h2 : Q-1 ≠ 2*K-1 := by omega
  have h3 : ¬ Q-1 < 6*b+2-2*c := by omega
  simp only [leftEvenFn, if_neg h1, if_neg h2, if_neg h3]

include hc hb in
theorem middle_difference {e : Nat} (he : 2*K ≤ e) (heq : e < Q-2) :
    adiff (CF e) (CF (e+1)) = edgeDiff (2*N-1) xs (6*b-2*c-e) := by
  have h1 : ¬ e < 2*K-1 := by omega
  have h2 : e ≠ 2*K-1 := by omega
  have h3 : e < 6*b+2-2*c := by omega
  have h4 : ¬ e+1 < 2*K-1 := by omega
  have h5 : e+1 ≠ 2*K-1 := by omega
  have h6 : e+1 < 6*b+2-2*c := by omega
  have hi : 6*b-2*c-e < 2*N-1 := by omega
  have hs1 : 6*b+1-2*c-e = (6*b-2*c-e)+1 := by omega
  have hs2 : 6*b+1-2*c-(e+1) = 6*b-2*c-e := by omega
  simp only [leftEvenFn, if_neg h1, if_neg h2, if_pos h3,
    if_neg h4, if_neg h5, if_pos h6, hs1, hs2]
  rw [path_edge xs hi, adiff_add, adiff_comm]

include hc hb hs in
theorem difference {e : Nat} (he : e < Q-1) : adiff (CF e) (CF (e+1)) = CD e := by
  by_cases hpre : e < 2*K-2
  · simp only [leftEvenDiff, if_pos hpre]
    exact prefix_difference hc hb hpre
  by_cases h1 : e=2*K-2
  · have hp : e+1=2*K-1 := by omega
    rw [hp, h1, prefix_end hc hb, zero_value hc hb]
    simp only [leftEvenDiff, Nat.lt_irrefl, if_false, if_true]
    unfold adiff
    omega
  by_cases h2 : e=2*K-1
  · have hp : e+1=2*K := by omega
    rw [hp, h2, zero_value hc hb, middle_first hc hb hs]
    have h3 : ¬ 2*K-1 < 2*K-2 := by omega
    have h4 : 2*K-1 ≠ 2*K-2 := by omega
    simp only [leftEvenDiff, if_neg h3, if_neg h4, if_true]
    unfold adiff
    omega
  by_cases hmid : e < Q-2
  · have hh : e < 6*b+1-2*c := by omega
    simp only [leftEvenDiff, if_neg hpre, if_neg h1, if_neg h2, if_pos hh]
    exact middle_difference hc hb (by omega) hmid
  · have hm : e=Q-2 := by omega
    have hp : e+1=Q-1 := by omega
    have hh : ¬ e < 6*b+1-2*c := by omega
    simp only [leftEvenDiff, if_neg hpre, if_neg h1, if_neg h2, if_neg hh]
    rw [hp, hm, middle_last hc hb hs, end_value hc hb]
    unfold adiff
    omega

include hc hb in
theorem prefix_diff_region {e : Nat} (he : e < 2*K-2) :
    2*N+1 ≤ skipTwo (6*b+2-2*c) (2*A-1) (2*B-1) e ∧
      skipTwo (6*b+2-2*c) (2*A-1) (2*B-1) e ≤ Q-1 ∧
      skipTwo (6*b+2-2*c) (2*A-1) (2*B-1) e ≠ 4*b-3 ∧
      skipTwo (6*b+2-2*c) (2*A-1) (2*B-1) e ≠ 4*b+4-2*c := by
  have hh := skipTwo_bound (top := 6*b+2-2*c) (a := 2*A-1) (b := 2*B-1) (n := 2*K-2)
    (by omega) (by omega) (by omega) he
  omega

include hc hb hs in
theorem diff_bound {e : Nat} (he : e < Q-1) : 1 ≤ CD e ∧ CD e ≤ Q-1 := by
  unfold leftEvenDiff
  split
  · have hh := prefix_diff_region hc hb (by omega)
    omega
  · split <;> (try split) <;> (try split)
    all_goals first
      | omega
      | (have hsrc := balanced_difference_bound hs (e := 6*b-2*c-e) (by omega)
         omega)

set_option maxHeartbeats 3000000 in
include hc hb hs in
theorem diff_injective {e d : Nat} (he : e < Q-1) (hd : d < Q-1)
    (hed : CD e=CD d) : e=d := by
  unfold leftEvenDiff at hed
  split at hed <;> (try split at hed) <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed) <;> (try split at hed)
  all_goals try have hepre := prefix_diff_region hc hb (e := e) (by omega)
  all_goals try have hdpre := prefix_diff_region hc hb (e := d) (by omega)
  all_goals try have hesrc := balanced_difference_bound hs (e := 6*b-2*c-e) (by omega)
  all_goals try have hdsrc := balanced_difference_bound hs (e := 6*b-2*c-d) (by omega)
  all_goals first
    | exact skipTwo_injective (top := 6*b+2-2*c) (a := 2*A-1) (b := 2*B-1) (n := 2*K-2) (i := e) (j := d) (by omega) (by omega) (by omega) (by omega) (by omega) hed
    | (have hh := graceful_edge_injective hs.1 (e := 6*b-2*c-e) (d := 6*b-2*c-d)
         (by simp; omega) (by simp; omega) hed
       omega)
    | omega

include hc hb hs in
theorem diff_surjective {y : Nat} (hy : 1 ≤ y) (hyq : y ≤ Q-1) :
    ∃ e, e < Q-1 ∧ CD e=y := by
  by_cases h1 : y=4*b-3
  · refine ⟨2*K-2, by omega, ?_⟩
    simp only [leftEvenDiff, Nat.lt_irrefl, if_false, if_true]
    omega
  by_cases h2 : y=4*b+4-2*c
  · refine ⟨2*K-1, by omega, ?_⟩
    have hh : ¬ 2*K-1 < 2*K-2 := by omega
    have hh' : 2*K-1 ≠ 2*K-2 := by omega
    simp only [leftEvenDiff, if_neg hh, if_neg hh', if_true]
    omega
  by_cases h3 : y=2*N
  · refine ⟨Q-2, by omega, ?_⟩
    have ha : ¬ Q-2 < 2*K-2 := by omega
    have hb : Q-2 ≠ 2*K-2 := by omega
    have hd : Q-2 ≠ 2*K-1 := by omega
    have he : ¬ Q-2 < 6*b+1-2*c := by omega
    simp only [leftEvenDiff, if_neg ha, if_neg hb, if_neg hd, if_neg he]
    omega
  by_cases hlow : y < 2*N
  · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage hs.1 hy (by simp; omega)
    simp only [Nat.one_mul] at hd
    refine ⟨Q-3-d, by omega, ?_⟩
    have ha : ¬ Q-3-d < 2*K-2 := by omega
    have hb : Q-3-d ≠ 2*K-2 := by omega
    have hc : Q-3-d ≠ 2*K-1 := by omega
    have he : Q-3-d < 6*b+1-2*c := by omega
    have hv : 6*b-2*c-(Q-3-d)=d := by omega
    simp only [leftEvenDiff, if_neg ha, if_neg hb, if_neg hc, if_pos he, hv, hdy]
  · obtain ⟨e, he, hey⟩ := skipTwo_surjective (top := 6*b+2-2*c) (a := 2*A-1) (b := 2*B-1) (n := 2*K-2)
      (by omega) (by omega) (by omega) (y := y) (by omega) (by omega) (by omega) (by omega)
    exact ⟨e, by omega, by simp only [leftEvenDiff, if_pos he, hey]⟩

include hc hb hs in
theorem alpha {e : Nat} (he : e < Q-1) : Crosses (3*b+1-c-1) (CF e) (CF (e+1)) := by
  by_cases hp : e < 2*K-2
  · have h1 : e < 2*K-1 := by omega
    have h2 : e+1 < 2*K-1 := by omega
    simp only [leftEvenFn, if_pos h1, if_pos h2]
    have heq : e%2=0 ∨ (e+1)%2=0 := by omega
    rcases heq with hq | hq
    · have hn : (e+1)%2≠0 := by omega
      have hh := skipTwo_bound (top := Q) (a := A) (b := B) (n := K)
        (by omega) (by omega) (by omega) (i := e/2) (by omega)
      simp only [skipEvenPrefix, if_pos hq, if_neg hn]
      unfold Crosses
      omega
    · have hn : e%2≠0 := by omega
      have hh := skipTwo_bound (top := Q) (a := A) (b := B) (n := K)
        (by omega) (by omega) (by omega) (i := (e+1)/2) (by omega)
      simp only [skipEvenPrefix, if_pos hq, if_neg hn]
      unfold Crosses
      omega
  by_cases h1 : e=2*K-2
  · have hh : e+1=2*K-1 := by omega
    rw [hh, h1, prefix_end hc hb, zero_value hc hb]
    unfold Crosses
    omega
  by_cases h2 : e=2*K-1
  · have hh : e+1=2*K := by omega
    rw [hh, h2, zero_value hc hb, middle_first hc hb hs]
    unfold Crosses
    omega
  by_cases hmid : e < Q-2
  · have h3 : e < 6*b+2-2*c := by omega
    have h4 : ¬ e < 2*K-1 := by omega
    have h5 : e+1 < 6*b+2-2*c := by omega
    have h6 : ¬ e+1 < 2*K-1 := by omega
    have h7 : e+1 ≠ 2*K-1 := by omega
    have hv1 : 6*b+1-2*c-e=6*b-2*c-e+1 := by omega
    have hv2 : 6*b+1-2*c-(e+1)=6*b-2*c-e := by omega
    have hi : 6*b-2*c-e<2*N-1 := by omega
    have hcross := hs.2.1 (6*b-2*c-e) (List.mem_range.mpr (by simpa using hi))
    rw [path_parent hi] at hcross
    simp only [leftEvenFn, if_neg h4, if_neg h2, if_pos h3,
      if_neg h6, if_neg h7, if_pos h5, hv1, hv2]
    unfold Crosses at *
    omega
  · have hm : e=Q-2 := by omega
    have hh : e+1=Q-1 := by omega
    rw [hh, hm, middle_last hc hb hs, end_value hc hb]
    unfold Crosses
    omega

include hc hb hs in
theorem cracked : Cracked (3*b+1-c) b 1 CF := by
  have hq : 2*(3*b+1-c)+1=Q := by omega
  have hh : Q-b=H := by omega
  constructor
  · intro i hi
    simpa only [hq, hh] using vertex_bound hc hb hs (i := i) (by omega)
  · intro i j hi hj he
    exact vertex_injective hc hb hs (by omega) (by omega) he
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := vertex_surjective hc hb hs (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    rw [difference hc hb hs (by omega)]
    simpa only [hq] using diff_bound hc hb hs (e := e) (by omega)
  · intro e d he hd hed
    rw [difference hc hb hs (by omega), difference hc hb hs (by omega)] at hed
    exact diff_injective hc hb hs (by omega) (by omega) hed
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := diff_surjective hc hb hs hy (by omega)
    refine ⟨e, by omega, ?_⟩
    rw [difference hc hb hs he, hey]
  · intro e he
    exact alpha hc hb hs (by omega)
  · have h0 : 0 < 2*K-1 := by omega
    simp only [leftEvenFn, if_pos h0]
    unfold skipEvenPrefix skipTwo
    split <;> (try split) <;> (try split) <;> omega
  · rw [hq, end_value hc hb]
    omega

end LeftEven

theorem hasHole_left_even (b c : Nat) (hc : 4 ≤ c) (hb : 2*c-5 ≤ b) :
    HasHole (4*b-c) (2*b) := by
  obtain ⟨xs, hs⟩ := hasBalanced (b+c-4) (b+3-c) (by omega) (by omega)
  have hw := LeftEven.cracked hc hb hs
  have hp := crackedToHole_correct (b := b) (r := 3*b+1-c) (δ := 1)
    (by omega) (by omega) (by omega) hw
  have hm : (3*b+1-c)+b-1=4*b-c := by omega
  have hh : 2*b+1-1=2*b := by omega
  exact ⟨_, by simpa only [hm, hh] using hp⟩

end Spider.Paths
