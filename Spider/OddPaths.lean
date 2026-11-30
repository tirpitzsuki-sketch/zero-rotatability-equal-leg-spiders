import Spider.PathDefs
import Spider.Subdivision
import Spider.AlphaReflection
import Spider.BalancedPaths

/-!
# Odd-order alpha paths

For `t ≥ u+1`, a prefix with labels
`u, u+2*t+1, u-1, u+2*t+2, ..., 1, 2*u+2*t, 0`
is followed by the reverse of `B(t,t-u-1)`, shifted by `u+1`.
This uniform formula includes `u=0` and the formerly exceptional small
parameters.  Every claim below is about the actual consecutive path edges.
-/

namespace Spider.Paths

open Subdivision

theorem balanced_value_bound {t s i : Nat} {xs : List Nat}
    (hb : Balanced t s xs) (hi : i < 2*t) : xs.getD i 0 < 2*t := by
  have hh := graceful_label_bound hb.1 (v := i) (by simp; omega)
  simp only [Nat.one_mul] at hh
  omega

theorem balanced_value_injective {t s i j : Nat} {xs : List Nat}
    (hb : Balanced t s xs) (hi : i < 2*t) (hj : j < 2*t)
    (he : xs.getD i 0 = xs.getD j 0) : i = j := by
  exact graceful_label_injective hb.1 (by simp; omega) (by simp; omega) he

theorem balanced_value_coverage {t s x : Nat} {xs : List Nat}
    (hb : Balanced t s xs) (hx : x < 2*t) :
    ∃ i, i < 2*t ∧ xs.getD i 0 = x := by
  obtain ⟨i, hi, hix⟩ := graceful_label_coverage hb.1 (x := x) (by simp; omega)
  exact ⟨i, by simp only [Nat.one_mul] at hi; omega, hix⟩

theorem balanced_difference_bound {t s e : Nat} {xs : List Nat}
    (hb : Balanced t s xs) (he : e < 2*t-1) :
    1 ≤ edgeDiff (2*t-1) xs e ∧ edgeDiff (2*t-1) xs e < 2*t := by
  have hh := graceful_edge_bound hb.1 (e := e) (by simpa using he)
  simp only [Nat.one_mul] at hh
  omega

def oddFn (u t : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i ≤ 2*u then
    if i % 2 = 0 then u-i/2 else u+2*t+1+i/2
  else xs.getD (2*(u+t)-i) 0 + u+1

section OddConstruction

variable {u t : Nat} {xs : List Nat}
variable (hu : u+1 ≤ t) (hb : Balanced t (t-u-1) xs)

local notation "OF" => oddFn u t xs
local notation "Q" => 2*(u+t)

include hu hb in
theorem oddFn_bound {i : Nat} (hi : i ≤ Q) : OF i ≤ Q := by
  unfold oddFn
  split
  · split <;> omega
  · have hh := balanced_value_bound hb (i := Q-i) (by omega)
    omega

include hu hb in
theorem oddFn_injective {i j : Nat} (hi : i ≤ Q) (hj : j ≤ Q)
    (he : OF i = OF j) : i = j := by
  unfold oddFn at he
  split at he
  · split at he
    · split at he
      · split at he <;> omega
      · have hh := balanced_value_bound hb (i := Q-j) (by omega)
        omega
    · split at he
      · split at he <;> omega
      · have hh := balanced_value_bound hb (i := Q-j) (by omega)
        omega
  · split at he
    · have hh := balanced_value_bound hb (i := Q-i) (by omega)
      split at he <;> omega
    · have hij : xs.getD (Q-i) 0 = xs.getD (Q-j) 0 := by omega
      have hh := balanced_value_injective hb (i := Q-i) (j := Q-j) (by omega) (by omega) hij
      omega

include hu hb in
theorem oddFn_surjective {x : Nat} (hx : x ≤ Q) : ∃ i, i ≤ Q ∧ OF i = x := by
  by_cases hlo : x ≤ u
  · refine ⟨2*(u-x), by omega, ?_⟩
    have hp : 2*(u-x) ≤ 2*u := by omega
    simp only [oddFn, if_pos hp, Nat.mul_mod_right, if_true]
    omega
  · by_cases hhi : u+2*t < x
    · refine ⟨2*(x-(u+2*t+1))+1, by omega, ?_⟩
      have hp : 2*(x-(u+2*t+1))+1 ≤ 2*u := by omega
      have hmod : (2*(x-(u+2*t+1))+1)%2 ≠ 0 := by omega
      simp only [oddFn, if_pos hp, if_neg hmod]
      omega
    · obtain ⟨j, hj, hjx⟩ := balanced_value_coverage hb (x := x-u-1) (by omega)
      refine ⟨Q-j, by omega, ?_⟩
      have hp : ¬ Q-j ≤ 2*u := by omega
      have he : Q-(Q-j) = j := by omega
      simp only [oddFn, if_neg hp, he, hjx]
      omega

include hu in
theorem oddFn_prefix_difference {e : Nat} (he : e < 2*u) :
    adiff (OF e) (OF (e+1)) = 2*t+e+1 := by
  have hp : e ≤ 2*u := by omega
  have hc : e+1 ≤ 2*u := by omega
  simp only [oddFn, if_pos hp, if_pos hc]
  split <;> split <;> unfold adiff <;> omega

include hu in
theorem oddFn_prefix_end : OF (2*u) = 0 := by
  simp [oddFn]

include hu hb in
theorem oddFn_tail_start : OF (2*u+1) = 2*t := by
  have hp : ¬ 2*u+1 ≤ 2*u := by omega
  have hi : Q-(2*u+1) = 2*t-1 := by omega
  simp only [oddFn, if_neg hp, hi, hb.2.2.2]
  omega

include hu hb in
theorem oddFn_bridge : adiff (OF (2*u)) (OF (2*u+1)) = 2*t := by
  rw [oddFn_prefix_end hu, oddFn_tail_start hu hb]
  simp [adiff]

include hu in
theorem oddFn_tail_difference {e : Nat} (he : 2*u < e) (heq : e < Q) :
    adiff (OF e) (OF (e+1)) = edgeDiff (2*t-1) xs (Q-e-1) := by
  have hp : ¬ e ≤ 2*u := by omega
  have hc : ¬ e+1 ≤ 2*u := by omega
  have hd : Q-e-1 < 2*t-1 := by omega
  have h1 : Q-e-1+1 = Q-e := by omega
  have h2 : Q-(e+1) = Q-e-1 := by omega
  rw [path_edge xs hd]
  simp only [oddFn, if_neg hp, if_neg hc, h1, h2]
  have ha := adiff_add (xs.getD (Q-e) 0) (xs.getD (Q-e-1) 0) (u+1)
  simpa [Nat.add_assoc, adiff_comm] using ha

include hu hb in
theorem oddFn_edges_bound {e : Nat} (he : e < Q) :
    1 ≤ adiff (OF e) (OF (e+1)) ∧ adiff (OF e) (OF (e+1)) ≤ Q := by
  by_cases hlo : e < 2*u
  · rw [oddFn_prefix_difference hu hlo]
    omega
  · by_cases heq : e = 2*u
    · rw [heq, oddFn_bridge hu hb]
      omega
    · rw [oddFn_tail_difference hu (by omega) he]
      have hh := balanced_difference_bound hb (e := Q-e-1) (by omega)
      omega

include hu hb in
theorem oddFn_edges_injective {e d : Nat} (he : e < Q) (hd : d < Q)
    (heq : adiff (OF e) (OF (e+1)) = adiff (OF d) (OF (d+1))) : e = d := by
  by_cases hep : e < 2*u
  · rw [oddFn_prefix_difference hu hep] at heq
    by_cases hdp : d < 2*u
    · rw [oddFn_prefix_difference hu hdp] at heq
      omega
    · by_cases hde : d = 2*u
      · rw [hde, oddFn_bridge hu hb] at heq
        omega
      · rw [oddFn_tail_difference hu (by omega) hd] at heq
        have hh := balanced_difference_bound hb (e := Q-d-1) (by omega)
        omega
  · by_cases hec : e = 2*u
    · rw [hec, oddFn_bridge hu hb] at heq
      by_cases hdp : d < 2*u
      · rw [oddFn_prefix_difference hu hdp] at heq
        omega
      · by_cases hde : d = 2*u
        · omega
        · rw [oddFn_tail_difference hu (by omega) hd] at heq
          have hh := balanced_difference_bound hb (e := Q-d-1) (by omega)
          omega
    · rw [oddFn_tail_difference hu (by omega) he] at heq
      have hh := balanced_difference_bound hb (e := Q-e-1) (by omega)
      by_cases hdp : d < 2*u
      · rw [oddFn_prefix_difference hu hdp] at heq
        omega
      · by_cases hde : d = 2*u
        · rw [hde, oddFn_bridge hu hb] at heq
          omega
        · rw [oddFn_tail_difference hu (by omega) hd] at heq
          have hi := graceful_edge_injective hb.1 (e := Q-e-1) (d := Q-d-1)
            (by simp; omega) (by simp; omega) heq
          omega

include hu hb in
theorem oddFn_edges_surjective {x : Nat} (hx : 1 ≤ x) (hxq : x ≤ Q) :
    ∃ e, e < Q ∧ adiff (OF e) (OF (e+1)) = x := by
  by_cases hh : 2*t < x
  · refine ⟨x-2*t-1, by omega, ?_⟩
    rw [oddFn_prefix_difference hu (by omega)]
    omega
  · by_cases he : x = 2*t
    · refine ⟨2*u, by omega, ?_⟩
      rw [oddFn_bridge hu hb, he]
    · obtain ⟨d, hd, hdx⟩ := graceful_edges_coverage hb.1 (d := x) hx (by simp; omega)
      simp only [Nat.one_mul] at hd
      refine ⟨Q-d-1, by omega, ?_⟩
      rw [oddFn_tail_difference hu (by omega) (by omega)]
      have hi : Q-(Q-d-1)-1 = d := by omega
      rw [hi, hdx]

include hu hb in
theorem oddFn_graceful : Graceful 1 Q (labelsFrom Q OF) := by
  have build := graceful_of_bijections 1 Q OF
  simp only [Nat.one_mul] at build
  apply build
  · intro i hi
    exact oddFn_bound hu hb (by simpa using hi)
  · intro i j hi hj heq
    exact oddFn_injective hu hb (by simpa using hi) (by simpa using hj) heq
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := oddFn_surjective hu hb (by simpa using hy)
    exact ⟨i, by simpa using hi, hiy⟩
  · intro e he
    have he' : e < Q := by simpa using he
    rw [path_parent he']
    simpa using oddFn_edges_bound hu hb he'
  · intro e d he hd heq
    have he' : e < Q := by simpa using he
    have hd' : d < Q := by simpa using hd
    rw [path_parent he', path_parent hd'] at heq
    exact oddFn_edges_injective hu hb he' hd' heq
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := oddFn_edges_surjective hu hb hy (by simpa using hyq)
    refine ⟨e, by simpa using he, ?_⟩
    rw [path_parent he]
    exact hey

include hu hb in
theorem oddFn_crosses {e : Nat} (he : e < Q) : Crosses (u+t) (OF e) (OF (e+1)) := by
  by_cases hp : e < 2*u
  · have he0 : e ≤ 2*u := by omega
    have he1 : e+1 ≤ 2*u := by omega
    simp only [oddFn, if_pos he0, if_pos he1]
    unfold Crosses
    split <;> split <;> omega
  · by_cases hec : e = 2*u
    · rw [hec, oddFn_prefix_end hu, oddFn_tail_start hu hb]
      unfold Crosses
      omega
    · have hidx : Q-e-1 < 2*t-1 := by omega
      have hcross := hb.2.1 (Q-e-1) (by simpa using hidx)
      rw [path_parent hidx] at hcross
      have hi1 : Q-e-1+1 = Q-e := by omega
      have hi2 : Q-(e+1) = Q-e-1 := by omega
      have hi3 : ¬ e ≤ 2*u := by omega
      have hi4 : ¬ e+1 ≤ 2*u := by omega
      rw [hi1] at hcross
      simp only [oddFn, if_neg hi3, if_neg hi4, hi2]
      unfold Crosses at *
      omega

include hu hb in
theorem oddFn_alpha : Alpha 1 Q (u+t) (labelsFrom Q OF) := by
  intro e he
  have he' : e < Q := by simpa using he
  rw [path_parent he', labelsFrom_getD OF (by omega), labelsFrom_getD OF (by omega)]
  exact oddFn_crosses hu hb he'

include hu hb in
theorem odd_of_balanced : Odd (u+t) u (labelsFrom Q OF) := by
  refine ⟨oddFn_graceful hu hb, oddFn_alpha hu hb, ?_, ?_⟩
  · rw [labelsFrom_getD OF (by omega)]
    simp [oddFn]
  · rw [labelsFrom_getD OF (by omega)]
    have hp : ¬ Q ≤ 2*u := by omega
    simp only [oddFn, if_neg hp, Nat.sub_self, hb.2.2.1]
    omega

end OddConstruction

theorem odd_reflect {n u : Nat} {xs : List Nat} (hu : u ≤ n) (ho : Odd n u xs) :
    Odd n (n-u) (reflectLabels n (2*n) xs) := by
  have hc : n ≤ 1*(2*n) := by omega
  have hlen := graceful_length ho.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.one_mul] using reflect_graceful hc ho.1 ho.2.1
  · simpa only [Nat.one_mul] using reflect_alpha ho.1 ho.2.1
  · unfold reflectLabels
    rw [getD_map_valid _ (by simp only [Nat.one_mul] at hlen; omega) 0 0, ho.2.2.1]
    simp [alphaReflect, hu]
  · unfold reflectLabels
    rw [getD_map_valid _ (by simp only [Nat.one_mul] at hlen; omega) 0 0, ho.2.2.2]
    simp [alphaReflect]

theorem hasOdd_lower_of_balanced
    (B : ∀ n s : Nat, 0 < n → s < n → HasBalanced n s)
    (n u : Nat) (hnu : 2*u < n) : HasOdd n u := by
  obtain ⟨xs, hB⟩ := B (n-u) (n-u-u-1) (by omega) (by omega)
  have hodd := odd_of_balanced (u := u) (t := n-u) (by omega) hB
  have hsum : u+(n-u) = n := by omega
  rw [hsum] at hodd
  exact ⟨_, hodd⟩

/-- The complete odd-order family, reduced to the ordinary balanced-path
existence theorem.  The balanced family is an explicit premise here. -/
theorem hasOdd_of_balanced
    (B : ∀ n s : Nat, 0 < n → s < n → HasBalanced n s)
    (n u : Nat) (hn : 0 < n) (hu : u ≤ n) (hne : 2*u ≠ n) : HasOdd n u := by
  by_cases hl : 2*u < n
  · exact hasOdd_lower_of_balanced B n u hl
  · obtain ⟨xs, ho⟩ := hasOdd_lower_of_balanced B n (n-u) (by omega)
    have href := odd_reflect (u := n-u) (by omega) ho
    have hh : n-(n-u) = u := by omega
    rw [hh] at href
    exact ⟨_, href⟩

/-- Every admissible odd-order alpha path exists, with no construction
oracle or finite search hypothesis. -/
theorem hasOdd (n u : Nat) (hn : 0 < n) (hu : u ≤ n) (hne : 2*u ≠ n) : HasOdd n u := by
  exact hasOdd_of_balanced hasBalanced n u hn hu hne

end Spider.Paths
