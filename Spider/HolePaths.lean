import Spider.HoleSemantics
import Spider.FiniteBijection
import Spider.BalancedPaths

namespace Spider.Paths

theorem map_range_perm_erased (n lo size hole : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → lo ≤ f i ∧ f i < lo+size ∧ f i ≠ hole)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hs : ∀ y, lo ≤ y → y < lo+size → y ≠ hole → ∃ i, i < n ∧ f i = y) :
    ((List.range n).map f).Perm ((List.range' lo size).erase hole) := by
  have hn : (List.range' lo size).Nodup := List.nodup_range'
  apply perm_of_nodup_mem_iff
  · exact nodup_map_of_injOn f List.nodup_range
      (fun a ha b hbb he => hi a b (List.mem_range.mp ha) (List.mem_range.mp hbb) he)
  · exact hn.erase hole
  · intro y
    constructor
    · intro hy
      obtain ⟨i, hi', hiy⟩ := List.mem_map.mp hy
      have hh := hb i (List.mem_range.mp hi')
      apply hn.mem_erase_iff.mpr
      refine ⟨by omega, List.mem_range'_1.mpr ?_⟩
      omega
    · intro hy
      have hh := hn.mem_erase_iff.mp hy
      have hr := List.mem_range'_1.mp hh.2
      obtain ⟨i, hi', hiy⟩ := hs y hr.1 hr.2 hh.1
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi', hiy⟩

/-- Build the exact erased-label/erased-difference path proposition from
finite bijections.  All edges are consecutive edges of the actual path. -/
theorem hole_of_bijections (m h : Nat) (f : Nat → Nat)
    (vb : ∀ i, i ≤ 2*m+1 → f i ≤ 2*m+2 ∧ f i ≠ m+h)
    (vi : ∀ i j, i ≤ 2*m+1 → j ≤ 2*m+1 → f i = f j → i = j)
    (vs : ∀ y, y ≤ 2*m+2 → y ≠ m+h → ∃ i, i ≤ 2*m+1 ∧ f i = y)
    (eb : ∀ e, e < 2*m+1 → 1 ≤ adiff (f e) (f (e+1)) ∧
      adiff (f e) (f (e+1)) ≤ 2*m+2 ∧ adiff (f e) (f (e+1)) ≠ h)
    (ei : ∀ e d, e < 2*m+1 → d < 2*m+1 →
      adiff (f e) (f (e+1)) = adiff (f d) (f (d+1)) → e=d)
    (es : ∀ y, 1 ≤ y → y ≤ 2*m+2 → y ≠ h → ∃ e, e < 2*m+1 ∧
      adiff (f e) (f (e+1)) = y)
    (ac : ∀ e, e < 2*m+1 → Crosses m (f e) (f (e+1)))
    (first : f 0 = m) (last : f (2*m+1) = 2*m+3-h) :
    Hole m h (labelsFrom (2*m+1) f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hh := map_range_perm_erased (2*m+2) 0 (2*m+3) (m+h) f
      (fun i hi => by have := vb i (by omega); omega)
      (fun i j hi hj he => vi i j (by omega) (by omega) he)
      (fun y _ hy hne => by
        obtain ⟨i, hi, hiy⟩ := vs y (by omega) hne
        exact ⟨i, by omega, hiy⟩)
    simpa [labelsFrom, List.range_eq_range', Nat.add_assoc] using hh
  · have heq : edgeDiffs 1 (2*m+1) (labelsFrom (2*m+1) f) =
        (List.range (2*m+1)).map (fun e => adiff (f e) (f (e+1))) := by
      unfold edgeDiffs
      simp only [Nat.one_mul]
      apply List.map_congr_left
      intro e he
      have he' := List.mem_range.mp he
      rw [path_edge _ he', labelsFrom_getD f (by omega), labelsFrom_getD f (by omega)]
    rw [heq]
    apply map_range_perm_erased
    · intro e he
      have := eb e he
      omega
    · exact ei
    · intro y hy hyq hne
      exact es y hy (by omega) hne
  · intro e he
    have he' : e < 2*m+1 := by simpa using he
    rw [path_parent he', labelsFrom_getD f (by omega), labelsFrom_getD f (by omega)]
    exact ac e he'
  · rw [labelsFrom_getD f (by omega)]
    exact first
  · rw [labelsFrom_getD f (by omega)]
    exact last

def criticalOddFn (b i : Nat) : Nat :=
  if i % 2 = 0 then
    if i/2 ≤ b then 3*b-1-i/2 else i/2-b-1
  else
    if i/2 < b then 3*b+i/2
    else if i/2 < 2*b then 7*b-i/2 else 7*b-i/2-1

def criticalOddDiff (b e : Nat) : Nat :=
  if e < 2*b then e+1 else if e = 2*b then 4*b+1
  else if e < 4*b then 8*b+1-e else 8*b-e

theorem criticalOdd_bound {b i : Nat} (hb : 1 ≤ b) (hi : i < 6*b) :
    criticalOddFn b i ≤ 6*b ∧ criticalOddFn b i ≠ 5*b := by
  unfold criticalOddFn
  split <;> (try split) <;> (try split) <;> omega

theorem criticalOdd_injective {b i j : Nat} (hb : 1 ≤ b)
    (hi : i < 6*b) (hj : j < 6*b) (he : criticalOddFn b i = criticalOddFn b j) : i=j := by
  unfold criticalOddFn at he
  split at he <;> (try split at he) <;> (try split at he) <;>
    (try split at he) <;> (try split at he) <;> (try split at he) <;> omega

theorem criticalOdd_surjective {b y : Nat} (hb : 1 ≤ b)
    (hy : y ≤ 6*b) (hne : y ≠ 5*b) :
    ∃ i, i < 6*b ∧ criticalOddFn b i = y := by
  by_cases hlo : y ≤ 3*b-1
  · by_cases hhi : 2*b-1 ≤ y
    · refine ⟨2*(3*b-1-y), by omega, ?_⟩
      unfold criticalOddFn
      split <;> (try split) <;> (try split) <;> omega
    · refine ⟨2*(y+b+1), by omega, ?_⟩
      unfold criticalOddFn
      split <;> (try split) <;> (try split) <;> omega
  · by_cases hmid : y < 4*b
    · refine ⟨2*(y-3*b)+1, by omega, ?_⟩
      unfold criticalOddFn
      split <;> (try split) <;> (try split) <;> omega
    · by_cases htop : 5*b < y
      · refine ⟨2*(7*b-y)+1, by omega, ?_⟩
        unfold criticalOddFn
        split <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*(7*b-y-1)+1, by omega, ?_⟩
        unfold criticalOddFn
        split <;> (try split) <;> (try split) <;> omega

set_option maxHeartbeats 3000000 in
theorem criticalOdd_difference {b e : Nat} (hb : 1 ≤ b) (he : e < 6*b-1) :
    adiff (criticalOddFn b e) (criticalOddFn b (e+1)) = criticalOddDiff b e := by
  unfold criticalOddFn criticalOddDiff
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    unfold adiff <;> omega

theorem criticalOdd_diff_bound {b e : Nat} (hb : 1 ≤ b) (he : e < 6*b-1) :
    1 ≤ criticalOddDiff b e ∧ criticalOddDiff b e ≤ 6*b ∧ criticalOddDiff b e ≠ 2*b+1 := by
  unfold criticalOddDiff
  split <;> (try split) <;> (try split) <;> omega

theorem criticalOdd_diff_injective {b e d : Nat} (hb : 1 ≤ b)
    (he : e < 6*b-1) (hd : d < 6*b-1) (hed : criticalOddDiff b e = criticalOddDiff b d) : e=d := by
  unfold criticalOddDiff at hed
  split at hed <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed) <;> omega

theorem criticalOdd_diff_surjective {b y : Nat} (hb : 1 ≤ b)
    (hy0 : 1 ≤ y) (hy : y ≤ 6*b) (hne : y ≠ 2*b+1) :
    ∃ e, e < 6*b-1 ∧ criticalOddDiff b e = y := by
  by_cases hlo : y ≤ 2*b
  · refine ⟨y-1, by omega, ?_⟩
    unfold criticalOddDiff
    split <;> (try split) <;> (try split) <;> omega
  · by_cases hc : y = 4*b+1
    · refine ⟨2*b, by omega, ?_⟩
      simp [criticalOddDiff, hc]
    · by_cases hhi : 4*b+1 < y
      · refine ⟨8*b+1-y, by omega, ?_⟩
        unfold criticalOddDiff
        split <;> (try split) <;> (try split) <;> omega
      · refine ⟨8*b-y, by omega, ?_⟩
        unfold criticalOddDiff
        split <;> (try split) <;> (try split) <;> omega

theorem criticalOdd_alpha {b e : Nat} (hb : 1 ≤ b) (he : e < 6*b-1) :
    Crosses (3*b-1) (criticalOddFn b e) (criticalOddFn b (e+1)) := by
  unfold criticalOddFn Crosses
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem criticalOdd_correct {b : Nat} (hb : 1 ≤ b) :
    Hole (3*b-1) (2*b+1) (labelsFrom (6*b-1) (criticalOddFn b)) := by
  have hq : 2*(3*b-1)+1 = 6*b-1 := by omega
  have ht : 2*(3*b-1)+2 = 6*b := by omega
  have hh : (3*b-1)+(2*b+1) = 5*b := by omega
  rw [← hq]
  apply hole_of_bijections
  · intro i hi
    simpa only [ht, hh] using criticalOdd_bound hb (i := i) (by omega)
  · intro i j hi hj he
    exact criticalOdd_injective hb (by omega) (by omega) he
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := criticalOdd_surjective hb (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    rw [criticalOdd_difference hb (by omega)]
    simpa only [ht] using criticalOdd_diff_bound hb (e := e) (by omega)
  · intro e d he hd hed
    rw [criticalOdd_difference hb (by omega), criticalOdd_difference hb (by omega)] at hed
    exact criticalOdd_diff_injective hb (by omega) (by omega) hed
  · intro y hy0 hy hne
    obtain ⟨e, he, hey⟩ := criticalOdd_diff_surjective hb hy0 (by omega) hne
    refine ⟨e, by omega, ?_⟩
    rw [criticalOdd_difference hb he, hey]
  · intro e he
    exact criticalOdd_alpha hb (by omega)
  · simp [criticalOddFn]
  · rw [hq]
    unfold criticalOddFn
    split <;> (try split) <;> (try split) <;> omega

def criticalEvenFn (b i : Nat) : Nat :=
  if i % 2 = 0 then
    if i/2 < b then 3*b-2-i/2 else i/2-b
  else
    if i/2 < b then 3*b-1+i/2
    else if i/2 < 2*b then 7*b-2-i/2 else 7*b-3-i/2

def criticalEvenDiff (b e : Nat) : Nat :=
  if e < 2*b-1 then e+1 else if e = 2*b-1 then 4*b-2
  else if e < 4*b then 8*b-2-e else 8*b-3-e

theorem criticalEven_bound {b i : Nat} (hb : 2 ≤ b) (hi : i < 6*b-2) :
    criticalEvenFn b i ≤ 6*b-2 ∧ criticalEvenFn b i ≠ 5*b-2 := by
  unfold criticalEvenFn
  split <;> (try split) <;> (try split) <;> omega

theorem criticalEven_injective {b i j : Nat} (hb : 2 ≤ b)
    (hi : i < 6*b-2) (hj : j < 6*b-2) (he : criticalEvenFn b i = criticalEvenFn b j) : i=j := by
  unfold criticalEvenFn at he
  split at he <;> (try split at he) <;> (try split at he) <;>
    (try split at he) <;> (try split at he) <;> (try split at he) <;> omega

theorem criticalEven_surjective {b y : Nat} (hb : 2 ≤ b)
    (hy : y ≤ 6*b-2) (hne : y ≠ 5*b-2) :
    ∃ i, i < 6*b-2 ∧ criticalEvenFn b i = y := by
  by_cases hlo : y ≤ 3*b-2
  · by_cases hhi : 2*b-1 ≤ y
    · refine ⟨2*(3*b-2-y), by omega, ?_⟩
      unfold criticalEvenFn
      split <;> (try split) <;> (try split) <;> omega
    · refine ⟨2*(y+b), by omega, ?_⟩
      unfold criticalEvenFn
      split <;> (try split) <;> (try split) <;> omega
  · by_cases hmid : y ≤ 4*b-2
    · refine ⟨2*(y-(3*b-1))+1, by omega, ?_⟩
      unfold criticalEvenFn
      split <;> (try split) <;> (try split) <;> omega
    · by_cases htop : 5*b-2 < y
      · refine ⟨2*(7*b-2-y)+1, by omega, ?_⟩
        unfold criticalEvenFn
        split <;> (try split) <;> (try split) <;> omega
      · refine ⟨2*(7*b-3-y)+1, by omega, ?_⟩
        unfold criticalEvenFn
        split <;> (try split) <;> (try split) <;> omega

set_option maxHeartbeats 3000000 in
theorem criticalEven_difference {b e : Nat} (hb : 2 ≤ b) (he : e < 6*b-3) :
    adiff (criticalEvenFn b e) (criticalEvenFn b (e+1)) = criticalEvenDiff b e := by
  unfold criticalEvenFn criticalEvenDiff
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    unfold adiff <;> omega

theorem criticalEven_diff_bound {b e : Nat} (hb : 2 ≤ b) (he : e < 6*b-3) :
    1 ≤ criticalEvenDiff b e ∧ criticalEvenDiff b e ≤ 6*b-2 ∧ criticalEvenDiff b e ≠ 2*b := by
  unfold criticalEvenDiff
  split <;> (try split) <;> (try split) <;> omega

theorem criticalEven_diff_injective {b e d : Nat} (hb : 2 ≤ b)
    (he : e < 6*b-3) (hd : d < 6*b-3) (hed : criticalEvenDiff b e = criticalEvenDiff b d) : e=d := by
  unfold criticalEvenDiff at hed
  split at hed <;> (try split at hed) <;> (try split at hed) <;>
    (try split at hed) <;> (try split at hed) <;> (try split at hed) <;> omega

theorem criticalEven_diff_surjective {b y : Nat} (hb : 2 ≤ b)
    (hy0 : 1 ≤ y) (hy : y ≤ 6*b-2) (hne : y ≠ 2*b) :
    ∃ e, e < 6*b-3 ∧ criticalEvenDiff b e = y := by
  by_cases hlo : y < 2*b
  · refine ⟨y-1, by omega, ?_⟩
    unfold criticalEvenDiff
    split <;> (try split) <;> (try split) <;> omega
  · by_cases hc : y = 4*b-2
    · refine ⟨2*b-1, by omega, ?_⟩
      simp [criticalEvenDiff, hc]
    · by_cases hhi : 4*b-2 < y
      · refine ⟨8*b-2-y, by omega, ?_⟩
        unfold criticalEvenDiff
        split <;> (try split) <;> (try split) <;> omega
      · refine ⟨8*b-3-y, by omega, ?_⟩
        unfold criticalEvenDiff
        split <;> (try split) <;> (try split) <;> omega

theorem criticalEven_alpha {b e : Nat} (hb : 2 ≤ b) (he : e < 6*b-3) :
    Crosses (3*b-2) (criticalEvenFn b e) (criticalEvenFn b (e+1)) := by
  unfold criticalEvenFn Crosses
  split <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

theorem criticalEven_correct {b : Nat} (hb : 2 ≤ b) :
    Hole (3*b-2) (2*b) (labelsFrom (6*b-3) (criticalEvenFn b)) := by
  have hq : 2*(3*b-2)+1 = 6*b-3 := by omega
  have ht : 2*(3*b-2)+2 = 6*b-2 := by omega
  have hh : (3*b-2)+2*b = 5*b-2 := by omega
  rw [← hq]
  apply hole_of_bijections
  · intro i hi
    simpa only [ht, hh] using criticalEven_bound hb (i := i) (by omega)
  · intro i j hi hj he
    exact criticalEven_injective hb (by omega) (by omega) he
  · intro y hy hne
    obtain ⟨i, hi, hiy⟩ := criticalEven_surjective hb (y := y) (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  · intro e he
    rw [criticalEven_difference hb (by omega)]
    simpa only [ht] using criticalEven_diff_bound hb (e := e) (by omega)
  · intro e d he hd hed
    rw [criticalEven_difference hb (by omega), criticalEven_difference hb (by omega)] at hed
    exact criticalEven_diff_injective hb (by omega) (by omega) hed
  · intro y hy0 hy hne
    obtain ⟨e, he, hey⟩ := criticalEven_diff_surjective hb hy0 (by omega) hne
    refine ⟨e, by omega, ?_⟩
    rw [criticalEven_difference hb he, hey]
  · intro e he
    exact criticalEven_alpha hb (by omega)
  · simp [criticalEvenFn]
    omega
  · rw [hq]
    unfold criticalEvenFn
    split <;> (try split) <;> (try split) <;> omega

theorem hasHole_critical (h : Nat) (hh : 3 ≤ h) : HasHole (3*h/2-2) h := by
  by_cases hp : h%2 = 0
  · have hb : 2 ≤ h/2 := by omega
    have hh' : h = 2*(h/2) := by omega
    have hm : 3*h/2-2 = 3*(h/2)-2 := by omega
    have result : HasHole (3*(h/2)-2) (2*(h/2)) := ⟨_, criticalEven_correct hb⟩
    simpa only [← hm, ← hh'] using result
  · have hb : 1 ≤ h/2 := by omega
    have hh' : h = 2*(h/2)+1 := by omega
    have hm : 3*h/2-2 = 3*(h/2)-1 := by omega
    have result : HasHole (3*(h/2)-1) (2*(h/2)+1) := ⟨_, criticalOdd_correct hb⟩
    simpa only [← hm, ← hh'] using result

end Spider.Paths
