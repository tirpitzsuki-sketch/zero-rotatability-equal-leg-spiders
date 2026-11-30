import Spider.HoleCracked
import Spider.OddPaths

namespace Spider.Paths

theorem balanced_value_bound_all {n s : Nat} {xs : List Nat}
    (hb : Balanced n s xs) (hn : 0 < n) (i : Nat) : xs.getD i 0 < 2*n := by
  by_cases hi : i < 2*n
  · exact balanced_value_bound hb hi
  · have hl : xs.length = 2*n := by
      have hh := graceful_length hb.1
      simp only [Nat.one_mul] at hh
      omega
    have he : xs.length ≤ i := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none he, Option.getD_none]
    omega

def nearOddG (b x z : Nat) : Nat :=
  if z < b-x-1 then b-1-z else 5*b-2-z

def nearOddTail (b x i : Nat) : Nat :=
  if i%2=0 then (i-(4*b-2))/2 else 4*b+2*x-(i-(4*b-2))/2

def nearOddFn (b x : Nat) (a c : List Nat) (i : Nat) : Nat :=
  if i=0 then 0
  else if i ≤ 2*(b-x-1) then nearOddG b x (c.getD (2*(b-x-1)-i) 0)
  else if i ≤ 4*b-2 then a.getD (4*b-2-i) 0+b
  else nearOddTail b x i

def nearOddDiff (b x : Nat) (a c : List Nat) (e : Nat) : Nat :=
  if e=0 then 4*b-1
  else if e < 2*(b-x-1) then 4*b-1-edgeDiff (2*(b-x-1)-1) c (2*(b-x-1)-e-1)
  else if e = 2*(b-x-1) then 2*(b+x)
  else if e < 4*b-2 then edgeDiff (2*(b+x)-1) a (4*b-2-e-1)
  else if e = 4*b-2 then 2*(b+x)+1
  else (4*b+2*x)+(4*b-2)-e

theorem nearOddG_range {b x z : Nat} (hx : 2*x+2 ≤ b) (hz : z < 2*(b-x-1)) :
    (x+1 ≤ nearOddG b x z ∧ nearOddG b x z < b) ∨
      (3*b+2*x < nearOddG b x z ∧ nearOddG b x z < 4*b+x) := by
  unfold nearOddG
  split <;> omega

theorem nearOddG_injective {b x y z : Nat} (hx : 2*x+2 ≤ b)
    (hy : y < 2*(b-x-1)) (hz : z < 2*(b-x-1))
    (he : nearOddG b x y = nearOddG b x z) : y=z := by
  unfold nearOddG at he
  split at he <;> split at he <;> omega

theorem nearOddG_surjective {b x y : Nat} (hx : 2*x+2 ≤ b)
    (hy : (x+1 ≤ y ∧ y < b) ∨ (3*b+2*x < y ∧ y < 4*b+x)) :
    ∃ z, z < 2*(b-x-1) ∧ nearOddG b x z = y := by
  rcases hy with hy | hy
  · refine ⟨b-1-y, by omega, ?_⟩
    unfold nearOddG
    split <;> omega
  · refine ⟨5*b-2-y, by omega, ?_⟩
    unfold nearOddG
    split <;> omega

theorem nearOddTail_range {b x i : Nat} (hx : 2*x+2 ≤ b)
    (hi : 4*b-2 < i) (hiq : i < 4*b+2*x) :
    (1 ≤ nearOddTail b x i ∧ nearOddTail b x i ≤ x) ∨
      (4*b+x ≤ nearOddTail b x i ∧ nearOddTail b x i ≤ 4*b+2*x) := by
  unfold nearOddTail
  split <;> omega

theorem nearOddTail_injective {b x i j : Nat} (hx : 2*x+2 ≤ b)
    (hi : 4*b-2 < i) (hiq : i < 4*b+2*x) (hj : 4*b-2 < j) (hjq : j < 4*b+2*x)
    (he : nearOddTail b x i = nearOddTail b x j) : i=j := by
  unfold nearOddTail at he
  split at he <;> split at he <;> omega

theorem nearOddTail_surjective {b x y : Nat} (hx : 2*x+2 ≤ b)
    (hy : (1 ≤ y ∧ y ≤ x) ∨ (4*b+x ≤ y ∧ y ≤ 4*b+2*x)) :
    ∃ i, 4*b-2 < i ∧ i < 4*b+2*x ∧ nearOddTail b x i = y := by
  rcases hy with hy | hy
  · refine ⟨4*b-2+2*y, by omega, by omega, ?_⟩
    unfold nearOddTail
    split <;> omega
  · refine ⟨4*b-2+2*(4*b+2*x-y)+1, by omega, by omega, ?_⟩
    unfold nearOddTail
    split <;> omega

theorem nearOddG_difference {b x y z : Nat} (hx : 2*x+2 ≤ b)
    (hy : y < 2*(b-x-1)) (hz : z < 2*(b-x-1))
    (hc : Crosses (b-x-1-1) y z) :
    adiff (nearOddG b x y) (nearOddG b x z) = 4*b-1-adiff y z := by
  unfold nearOddG adiff Crosses at *
  split <;> split <;> omega

theorem nearOddG_cross {b x y z : Nat} (hx : 2*x+2 ≤ b)
    (hy : y < 2*(b-x-1)) (hz : z < 2*(b-x-1))
    (hc : Crosses (b-x-1-1) y z) :
    Crosses (2*b+x-1) (nearOddG b x y) (nearOddG b x z) := by
  unfold nearOddG Crosses at *
  split <;> split <;> omega

section NearOdd

variable {b x : Nat} {a c : List Nat}
variable (hx : 2*x+2 ≤ b)
variable (ha : Balanced (b+x) (b-1) a) (hc : Balanced (b-x-1) x c)

local notation "M" => b-x-1
local notation "N" => b+x
local notation "J" => 4*b-2
local notation "Q" => 4*b+2*x
local notation "H" => 3*b+2*x
local notation "CF" => nearOddFn b x a c
local notation "CD" => nearOddDiff b x a c

include hx ha hc in
theorem nearOdd_bound {i : Nat} (hi : i < Q) : CF i ≤ Q ∧ CF i ≠ H := by
  have ha' := balanced_value_bound_all ha (by omega) (J-i)
  have hc' := balanced_value_bound_all hc (by omega) (2*M-i)
  unfold nearOddFn nearOddG nearOddTail
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

set_option maxHeartbeats 3000000 in
include hx ha hc in
theorem nearOdd_injective {i j : Nat} (hi : i < Q) (hj : j < Q) (he : CF i = CF j) : i=j := by
  have hai := balanced_value_bound_all ha (by omega) (J-i)
  have haj := balanced_value_bound_all ha (by omega) (J-j)
  have hci := balanced_value_bound_all hc (by omega) (2*M-i)
  have hcj := balanced_value_bound_all hc (by omega) (2*M-j)
  unfold nearOddFn nearOddG nearOddTail at he
  split at he <;> (try split at he) <;> (try split at he) <;> (try split at he) <;>
    (try split at he) <;> (try split at he) <;> (try split at he) <;> (try split at he)
  all_goals first
    | omega
    | (have hget : c.getD (2*M-i) 0 = c.getD (2*M-j) 0 := by omega
       have hidx := balanced_value_injective hc (i := 2*M-i) (j := 2*M-j) (by omega) (by omega) hget
       omega)
    | (have hget : a.getD (J-i) 0 = a.getD (J-j) 0 := by omega
       have hidx := balanced_value_injective ha (i := J-i) (j := J-j) (by omega) (by omega) hget
       omega)

include hx hc in
theorem nearOdd_G_coverage {y : Nat}
    (hy : (x+1 ≤ y ∧ y < b) ∨ (H < y ∧ y < 4*b+x)) :
    ∃ i, 0 < i ∧ i ≤ 2*M ∧ CF i = y := by
  obtain ⟨z, hz, hzy⟩ := nearOddG_surjective hx hy
  obtain ⟨j, hj, hjz⟩ := balanced_value_coverage hc hz
  refine ⟨2*M-j, by omega, by omega, ?_⟩
  have hi : 2*M-j ≠ 0 := by omega
  have hib : 2*M-j ≤ 2*M := by omega
  have he : 2*M-(2*M-j) = j := by omega
  simp only [nearOddFn, if_neg hi, if_pos hib, he, hjz, hzy]

include hx ha in
theorem nearOdd_F_coverage {y : Nat} (hy : b ≤ y) (hyh : y < H) :
    ∃ i, 2*M < i ∧ i ≤ J ∧ CF i = y := by
  obtain ⟨j, hj, hjy⟩ := balanced_value_coverage ha (x := y-b) (by omega)
  refine ⟨J-j, by omega, by omega, ?_⟩
  have hi : J-j ≠ 0 := by omega
  have hig : ¬ J-j ≤ 2*M := by omega
  have hif : J-j ≤ J := by omega
  have he : J-(J-j) = j := by omega
  simp only [nearOddFn, if_neg hi, if_neg hig, if_pos hif, he, hjy]
  omega

include hx ha hc in
theorem nearOdd_surjective {y : Nat} (hy : y ≤ Q) (hne : y ≠ H) :
    ∃ i, i < Q ∧ CF i = y := by
  by_cases hz : y=0
  · refine ⟨0, by omega, ?_⟩
    simp [nearOddFn, hz]
  · by_cases hlo : y < b
    · by_cases hsmall : y ≤ x
      · obtain ⟨i, hi, hiq, hiy⟩ := nearOddTail_surjective hx (Or.inl ⟨by omega, hsmall⟩)
        refine ⟨i, hiq, ?_⟩
        have hi0 : i ≠ 0 := by omega
        have hig : ¬ i ≤ 2*M := by omega
        have hif : ¬ i ≤ J := by omega
        simp only [nearOddFn, if_neg hi0, if_neg hig, if_neg hif, hiy]
      · obtain ⟨i, hi0, hig, hiy⟩ := nearOdd_G_coverage (a := a) hx hc (Or.inl ⟨by omega, hlo⟩)
        exact ⟨i, by omega, hiy⟩
    · by_cases hmid : y < H
      · obtain ⟨i, hig, hif, hiy⟩ := nearOdd_F_coverage (c := c) hx ha (by omega) hmid
        exact ⟨i, by omega, hiy⟩
      · by_cases htop : y < 4*b+x
        · obtain ⟨i, hi0, hig, hiy⟩ := nearOdd_G_coverage (a := a) hx hc (Or.inr ⟨by omega, htop⟩)
          exact ⟨i, by omega, hiy⟩
        · obtain ⟨i, hi, hiq, hiy⟩ := nearOddTail_surjective hx (Or.inr ⟨by omega, hy⟩)
          refine ⟨i, hiq, ?_⟩
          have hi0 : i ≠ 0 := by omega
          have hig : ¬ i ≤ 2*M := by omega
          have hif : ¬ i ≤ J := by omega
          simp only [nearOddFn, if_neg hi0, if_neg hig, if_neg hif, hiy]

include hx hc in
theorem nearOdd_at_one : CF 1 = 4*b-1 := by
  have hi : 1 ≤ 2*M := by omega
  simp only [nearOddFn, Nat.one_ne_zero, if_false, if_pos hi, hc.2.2.2]
  unfold nearOddG
  split <;> omega

include hx hc in
theorem nearOdd_Glast : CF (2*M) = M := by
  have hi : 2*M ≠ 0 := by omega
  simp only [nearOddFn, if_neg hi, Nat.le_refl, if_true, Nat.sub_self, hc.2.2.1]
  unfold nearOddG
  split <;> omega

include hx ha in
theorem nearOdd_Ffirst : CF (2*M+1) = 3*b+x-1 := by
  have hi : 2*M+1 ≠ 0 := by omega
  have hig : ¬ 2*M+1 ≤ 2*M := by omega
  have hif : 2*M+1 ≤ J := by omega
  have hidx : J-(2*M+1) = 2*N-1 := by omega
  simp only [nearOddFn, if_neg hi, if_neg hig, if_pos hif, hidx, ha.2.2.2]
  omega

include hx ha in
theorem nearOdd_Flast : CF J = 2*b-1 := by
  have hi : J ≠ 0 := by omega
  have hig : ¬ J ≤ 2*M := by omega
  simp only [nearOddFn, if_neg hi, if_neg hig, Nat.le_refl, if_true, Nat.sub_self, ha.2.2.1]
  omega

include hx in
theorem nearOdd_Tfirst : CF (J+1) = Q := by
  have hi : J+1 ≠ 0 := by omega
  have hig : ¬ J+1 ≤ 2*M := by omega
  have hif : ¬ J+1 ≤ J := by omega
  simp only [nearOddFn, if_neg hi, if_neg hig, if_neg hif]
  unfold nearOddTail
  split <;> omega

include hx hc in
theorem nearOdd_Gdifference {e : Nat} (he : 0 < e) (hem : e < 2*M) :
    adiff (CF e) (CF (e+1)) = 4*b-1-edgeDiff (2*M-1) c (2*M-e-1) := by
  have he0 : e ≠ 0 := by omega
  have he1 : e+1 ≠ 0 := by omega
  have heg : e ≤ 2*M := by omega
  have he1g : e+1 ≤ 2*M := by omega
  have hj : 2*M-(e+1) = 2*M-e-1 := by omega
  have hj1 : 2*M-e-1+1 = 2*M-e := by omega
  have hidx : 2*M-e-1 < 2*M-1 := by omega
  have hcross := hc.2.1 (2*M-e-1) (by simpa using hidx)
  rw [path_parent hidx, hj1] at hcross
  simp only [nearOddFn, if_neg he0, if_neg he1, if_pos heg, if_pos he1g, hj]
  rw [adiff_comm, path_edge c hidx, hj1]
  exact nearOddG_difference hx
    (balanced_value_bound hc (by omega)) (balanced_value_bound hc (by omega)) hcross

include hx ha in
theorem nearOdd_Fdifference {e : Nat} (hem : 2*M < e) (hej : e < J) :
    adiff (CF e) (CF (e+1)) = edgeDiff (2*N-1) a (J-e-1) := by
  have he0 : e ≠ 0 := by omega
  have he1 : e+1 ≠ 0 := by omega
  have heg : ¬ e ≤ 2*M := by omega
  have he1g : ¬ e+1 ≤ 2*M := by omega
  have hef : e ≤ J := by omega
  have he1f : e+1 ≤ J := by omega
  have hj : J-(e+1) = J-e-1 := by omega
  have hj1 : J-e-1+1 = J-e := by omega
  have hidx : J-e-1 < 2*N-1 := by omega
  simp only [nearOddFn, if_neg he0, if_neg he1, if_neg heg, if_neg he1g,
    if_pos hef, if_pos he1f, hj]
  rw [adiff_add, path_edge a hidx, hj1, adiff_comm]

include hx in
theorem nearOdd_Tdifference {e : Nat} (hej : J < e) (heq : e < Q-1) :
    adiff (CF e) (CF (e+1)) = Q+J-e := by
  have he0 : e ≠ 0 := by omega
  have he1 : e+1 ≠ 0 := by omega
  have heg : ¬ e ≤ 2*M := by omega
  have he1g : ¬ e+1 ≤ 2*M := by omega
  have hef : ¬ e ≤ J := by omega
  have he1f : ¬ e+1 ≤ J := by omega
  simp only [nearOddFn, if_neg he0, if_neg he1, if_neg heg, if_neg he1g,
    if_neg hef, if_neg he1f]
  unfold nearOddTail adiff
  split <;> split <;> omega

include hx ha hc in
theorem nearOdd_difference {e : Nat} (he : e < Q-1) :
    adiff (CF e) (CF (e+1)) = CD e := by
  unfold nearOddDiff
  split
  · rename_i he0
    subst e
    rw [nearOdd_at_one hx hc]
    simp [nearOddFn, adiff]
  · split
    · exact nearOdd_Gdifference hx hc (by omega) (by assumption)
    · split
      · rename_i heq
        rw [heq, nearOdd_Glast hx hc, nearOdd_Ffirst hx ha]
        unfold adiff
        omega
      · split
        · exact nearOdd_Fdifference hx ha (by omega) (by assumption)
        · split
          · rename_i heq
            rw [heq, nearOdd_Flast hx ha, nearOdd_Tfirst hx]
            unfold adiff
            omega
          · exact nearOdd_Tdifference hx (by omega) he

include hx ha hc in
theorem nearOdd_diff_bound {e : Nat} (he : e < Q-1) : 1 ≤ CD e ∧ CD e ≤ Q-1 := by
  unfold nearOddDiff
  split
  · omega
  · split
    · have hh := balanced_difference_bound hc (e := 2*M-e-1) (by omega)
      omega
    · split
      · omega
      · split
        · have hh := balanced_difference_bound ha (e := J-e-1) (by omega)
          omega
        · split <;> omega

set_option maxHeartbeats 4000000 in
include hx ha hc in
theorem nearOdd_diff_injective {e d : Nat} (he : e < Q-1) (hd : d < Q-1) (hed : CD e = CD d) : e=d := by
  unfold nearOddDiff at hed
  split at hed <;> (try split at hed) <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed)
  all_goals try have hce := balanced_difference_bound hc (e := 2*M-e-1) (by omega)
  all_goals try have hcd := balanced_difference_bound hc (e := 2*M-d-1) (by omega)
  all_goals try have hae := balanced_difference_bound ha (e := J-e-1) (by omega)
  all_goals try have had := balanced_difference_bound ha (e := J-d-1) (by omega)
  all_goals first
    | omega
    | (have hget : edgeDiff (2*M-1) c (2*M-e-1) = edgeDiff (2*M-1) c (2*M-d-1) := by omega
       have hi := Subdivision.graceful_edge_injective hc.1
         (e := 2*M-e-1) (d := 2*M-d-1) (by simp; omega) (by simp; omega) hget
       omega)
    | (have hget : edgeDiff (2*N-1) a (J-e-1) = edgeDiff (2*N-1) a (J-d-1) := by omega
       have hi := Subdivision.graceful_edge_injective ha.1
         (e := J-e-1) (d := J-d-1) (by simp; omega) (by simp; omega) hget
       omega)

include hx ha hc in
theorem nearOdd_diff_surjective {y : Nat} (hy : 1 ≤ y) (hyq : y ≤ Q-1) :
    ∃ e, e < Q-1 ∧ CD e = y := by
  by_cases hlo : y < 2*N
  · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage ha.1 (d := y) hy (by simp; omega)
    simp only [Nat.one_mul] at hd
    refine ⟨J-d-1, by omega, ?_⟩
    have he0 : J-d-1 ≠ 0 := by omega
    have hem : ¬ J-d-1 < 2*M := by omega
    have hem' : ¬ J-d-1 = 2*M := by omega
    have hej : J-d-1 < J := by omega
    have hi : J-(J-d-1)-1 = d := by omega
    simp only [nearOddDiff, if_neg he0, if_neg hem, if_neg hem', if_pos hej, hi, hdy]
  · by_cases hmid : y = 2*N
    · refine ⟨2*M, by omega, ?_⟩
      have hm0 : 2*M ≠ 0 := by omega
      simp only [nearOddDiff, if_neg hm0, Nat.lt_irrefl, if_false, if_true, hmid]
    · by_cases hmid' : y = 2*N+1
      · refine ⟨J, by omega, ?_⟩
        have hj0 : J ≠ 0 := by omega
        have hjm : ¬ J < 2*M := by omega
        have hjm' : ¬ J = 2*M := by omega
        simp only [nearOddDiff, if_neg hj0, if_neg hjm, if_neg hjm', Nat.lt_irrefl, if_false, if_true, hmid']
      · by_cases hbelow : y < 4*b-1
        · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage hc.1 (d := 4*b-1-y) (by omega) (by simp; omega)
          simp only [Nat.one_mul] at hd
          refine ⟨2*M-d-1, by omega, ?_⟩
          have he0 : 2*M-d-1 ≠ 0 := by omega
          have hem : 2*M-d-1 < 2*M := by omega
          have hi : 2*M-(2*M-d-1)-1 = d := by omega
          simp only [nearOddDiff, if_neg he0, if_pos hem, hi, hdy]
          omega
        · by_cases hspecial : y = 4*b-1
          · refine ⟨0, by omega, ?_⟩
            simp [nearOddDiff, hspecial]
          · refine ⟨Q+J-y, by omega, ?_⟩
            have he0 : Q+J-y ≠ 0 := by omega
            have hem : ¬ Q+J-y < 2*M := by omega
            have hem' : ¬ Q+J-y = 2*M := by omega
            have hej : ¬ Q+J-y < J := by omega
            have hej' : ¬ Q+J-y = J := by omega
            simp only [nearOddDiff, if_neg he0, if_neg hem, if_neg hem', if_neg hej, if_neg hej']
            omega

include hx ha hc in
theorem nearOdd_alpha {e : Nat} (he : e < Q-1) : Crosses (2*b+x-1) (CF e) (CF (e+1)) := by
  by_cases h0 : e=0
  · subst e
    rw [nearOdd_at_one hx hc]
    simp only [nearOddFn, if_true]
    unfold Crosses
    omega
  · by_cases hG : e < 2*M
    · have he1 : e+1 ≠ 0 := by omega
      have heg : e ≤ 2*M := by omega
      have he1g : e+1 ≤ 2*M := by omega
      have hj : 2*M-(e+1) = 2*M-e-1 := by omega
      have hj1 : 2*M-e-1+1 = 2*M-e := by omega
      have hidx : 2*M-e-1 < 2*M-1 := by omega
      have hcross := hc.2.1 (2*M-e-1) (by simpa using hidx)
      rw [path_parent hidx, hj1] at hcross
      have hrev : Crosses (M-1) (c.getD (2*M-e) 0) (c.getD (2*M-e-1) 0) := by
        rcases hcross with hh | hh
        · exact Or.inr hh
        · exact Or.inl hh
      simp only [nearOddFn, if_neg h0, if_neg he1, if_pos heg, if_pos he1g, hj]
      exact nearOddG_cross hx (balanced_value_bound hc (by omega)) (balanced_value_bound hc (by omega)) hrev
    · by_cases hGe : e = 2*M
      · rw [hGe, nearOdd_Glast hx hc, nearOdd_Ffirst hx ha]
        unfold Crosses
        omega
      · by_cases hF : e < J
        · have he1 : e+1 ≠ 0 := by omega
          have heg : ¬ e ≤ 2*M := by omega
          have he1g : ¬ e+1 ≤ 2*M := by omega
          have hef : e ≤ J := by omega
          have he1f : e+1 ≤ J := by omega
          have hj : J-(e+1) = J-e-1 := by omega
          have hj1 : J-e-1+1 = J-e := by omega
          have hidx : J-e-1 < 2*N-1 := by omega
          have hcross := ha.2.1 (J-e-1) (by simpa using hidx)
          rw [path_parent hidx, hj1] at hcross
          simp only [nearOddFn, if_neg h0, if_neg he1, if_neg heg, if_neg he1g, if_pos hef, if_pos he1f, hj]
          unfold Crosses at *
          omega
        · by_cases hFe : e=J
          · rw [hFe, nearOdd_Flast hx ha, nearOdd_Tfirst hx]
            unfold Crosses
            omega
          · have he1 : e+1 ≠ 0 := by omega
            have heg : ¬ e ≤ 2*M := by omega
            have he1g : ¬ e+1 ≤ 2*M := by omega
            have hef : ¬ e ≤ J := by omega
            have he1f : ¬ e+1 ≤ J := by omega
            simp only [nearOddFn, if_neg h0, if_neg he1, if_neg heg, if_neg he1g, if_neg hef, if_neg he1f]
            unfold nearOddTail Crosses
            split <;> split <;> omega

include hx ha hc in
theorem nearOdd_cracked : Cracked (2*b+x) b 0 CF := by
  have hq : 2*(2*b+x)+0 = Q := by omega
  have hh : Q-b = H := by omega
  constructor
  · intro i hi
    simpa only [hq, hh] using nearOdd_bound hx ha hc (i := i) (by omega)
  · intro i j hi hj hij
    exact nearOdd_injective hx ha hc (by omega) (by omega) hij
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := nearOdd_surjective hx ha hc (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    rw [nearOdd_difference hx ha hc (by omega)]
    simpa only [hq] using nearOdd_diff_bound hx ha hc (e := e) (by omega)
  · intro e d he hd hed
    rw [nearOdd_difference hx ha hc (by omega), nearOdd_difference hx ha hc (by omega)] at hed
    exact nearOdd_diff_injective hx ha hc (by omega) (by omega) hed
  · intro y hy hyq
    obtain ⟨e, he, hey⟩ := nearOdd_diff_surjective hx ha hc hy (by omega)
    refine ⟨e, by omega, ?_⟩
    rw [nearOdd_difference hx ha hc he, hey]
  · intro e he
    exact nearOdd_alpha hx ha hc (by omega)
  · simp [nearOddFn]
  · have hi0 : Q-1 ≠ 0 := by omega
    have hig : ¬ Q-1 ≤ 2*M := by omega
    have hif : ¬ Q-1 ≤ J := by omega
    simp only [hq, nearOddFn, if_neg hi0, if_neg hig, if_neg hif]
    unfold nearOddTail
    split <;> omega

end NearOdd

theorem hasHole_near_odd (b x : Nat) (hx : 2*x+2 ≤ b) :
    HasHole (3*b+x-1) (2*b+1) := by
  obtain ⟨a, ha⟩ := hasBalanced (b+x) (b-1) (by omega) (by omega)
  obtain ⟨c, hc⟩ := hasBalanced (b-x-1) x (by omega) (by omega)
  have hw := nearOdd_cracked hx ha hc
  have hP := crackedToHole_correct (b := b) (r := 2*b+x) (δ := 0)
    (by omega) (by omega) (by omega) hw
  have hm : (2*b+x)+b-1 = 3*b+x-1 := by omega
  exact ⟨_, by simpa only [hm, Nat.sub_zero] using hP⟩

end Spider.Paths
