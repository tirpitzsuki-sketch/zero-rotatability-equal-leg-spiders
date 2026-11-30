import Spider.HoleCracked
import Spider.TailBlocks

namespace Spider.Paths.EvenNear

/-- The unit edge with its direction retained, rather than only its absolute
value. Both directions are used by the even near-critical construction. -/
def HasDirected (n s : Nat) (back : Bool) : Prop :=
  ∃ w : BalancedFn n s, ∃ p, p < 2*n-1 ∧
    w.f p = (if back then n else n-1) ∧
    w.f (p+1) = (if back then n-1 else n)

theorem directed_of_list {n s p : Nat} {back : Bool} {xs : List Nat}
    (hn : 0 < n) (hb : Balanced n s xs) (hp : p < 2*n-1)
    (hleft : xs.getD p 0 = if back then n else n-1)
    (hright : xs.getD (p+1) 0 = if back then n-1 else n) : HasDirected n s back :=
  ⟨BalancedFn.ofBalanced hn hb, p, hp, hleft, hright⟩

theorem directed_tail {n t s : Nat} {back : Bool} (hsn : s < n) (hst : s < t)
    (ht : HasDirected t s back) : HasDirected (n+t) s back := by
  obtain ⟨w⟩ := hasBalancedFn n s (by omega) hsn
  obtain ⟨u, p, hp, hl, hr⟩ := ht
  let z := tailWitness w u (by omega) (by omega) hsn hst
  refine ⟨z, 2*n+p, by omega, ?_, ?_⟩
  · change tailFn n t w.f u.f (2*n+p) = _
    rw [tailFn_tail, hl]
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hi : 2*n+p+1 = 2*n+(p+1) := by omega
    change tailFn n t w.f u.f (2*n+p+1) = _
    rw [hi, tailFn_tail, hr]
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem directed_reverse {n s : Nat} {back : Bool} (hn : 0 < n) (hs : s < n)
    (hb : HasDirected n s back) : HasDirected n (n-1-s) back := by
  obtain ⟨w, p, hp, hl, hr⟩ := hb
  let z := reverseWitness w hn hs
  refine ⟨z, 2*n-2-p, by omega, ?_, ?_⟩
  · change 2*n-1-w.f (2*n-1-(2*n-2-p)) = _
    rw [show 2*n-1-(2*n-2-p)=p+1 by omega, hr]
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  · change 2*n-1-w.f (2*n-1-(2*n-2-p+1)) = _
    rw [show 2*n-1-(2*n-2-p+1)=p by omega, hl]
    cases back <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem forward_two : HasDirected 2 1 false := by
  apply directed_of_list (p := 0) (xs := [1,2,0,3]) <;> decide

theorem backward_three : HasDirected 3 1 true := by
  apply directed_of_list (p := 3) (xs := [1,5,0,3,2,4]) <;> decide

theorem forward_one {n : Nat} (hn : 4 ≤ n) : HasDirected n 1 false := by
  have h := directed_tail (n := n-2) (by omega : 1 < n-2) (by decide : 1 < 2) forward_two
  have he : n-2+2=n := by omega
  simpa only [he] using h

theorem backward_one {n : Nat} (hn : n=3 ∨ 5 ≤ n) : HasDirected n 1 true := by
  rcases hn with rfl | hn
  · exact backward_three
  · have h := directed_tail (n := n-3) (by omega : 1 < n-3) (by decide : 1 < 3) backward_three
    have he : n-3+3=n := by omega
    simpa only [he] using h

def HasOddBackward (n : Nat) : Prop :=
  ∃ xs, Odd n 1 xs ∧ ∃ p, p < 2*n ∧ xs.getD p 0=n+1 ∧ xs.getD (p+1) 0=n

theorem odd_backward {n : Nat} (hn : n=3 ∨ 5 ≤ n) : HasOddBackward n := by
  rcases hn with rfl | hn
  · refine ⟨[1,6,0,4,3,5,2], ?_, 3, ?_, ?_, ?_⟩ <;> decide
  · have hf := forward_one (n := n-1) (by omega)
    obtain ⟨w, p, hp, hl, hr⟩ := directed_reverse (by omega) (by omega) hf
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
    let t := n-1
    have ht : 2 ≤ t := by dsimp [t]; omega
    have hsize : 1+t=n := by dsimp [t]; omega
    have hB : Balanced t (t-1-1) w.list := w.toBalanced (by omega)
    have hO := odd_of_balanced (u := 1) (t := t) ht hB
    let xs := labelsFrom (2*(1+t)) (oddFn 1 t w.list)
    have hO' : Odd n 1 xs := by simpa only [xs, hsize] using hO
    refine ⟨xs, hO', 2*n-p-1, by dsimp [t] at ht; omega, ?_, ?_⟩
    · change (labelsFrom (2*(1+t)) (oddFn 1 t w.list)).getD (2*n-p-1) 0=n+1
      rw [labelsFrom_getD _ (by omega)]
      have hi : ¬2*n-p-1 ≤ 2*1 := by dsimp [t] at ht; omega
      simp only [oddFn, if_neg hi, show 2*(1+t)-(2*n-p-1)=p+1 by omega]
      change (labelsFrom (2*(n-1)-1) w.f).getD (p+1) 0+1+1=n+1
      rw [labelsFrom_getD _ (by omega), hr]
      omega
    · change (labelsFrom (2*(1+t)) (oddFn 1 t w.list)).getD (2*n-p-1+1) 0=n
      rw [labelsFrom_getD _ (by omega)]
      have hi : ¬2*n-p-1+1 ≤ 2*1 := by dsimp [t] at ht; omega
      simp only [oddFn, if_neg hi, show 2*(1+t)-(2*n-p-1+1)=p by omega]
      change (labelsFrom (2*(n-1)-1) w.f).getD p 0+1+1=n
      rw [labelsFrom_getD _ (by omega), hl]
      omega

theorem central_eight : HasDirected 8 3 true := by
  apply directed_of_list (p := 13) (xs := [3,12,5,10,4,14,2,13,0,15,1,9,6,8,7,11]) <;> decide

theorem central_backward {s : Nat} (hs : 2 ≤ s) : HasDirected (2*s+2) s true := by
  by_cases hthree : s=3
  · subst s
    exact central_eight
  · obtain ⟨xs, ho, p, hp, hl, hr⟩ := odd_backward (n := s+1) (by omega)
    let z := oddPrefixWitness (n := s+1) (c := s) (v := 1) (by omega) rfl ho
    have hsize : (s+1)+s+1=2*s+2 := by omega
    have hb : HasDirected ((s+1)+s+1) s true := by
      refine ⟨z, 2*((s+1)+s+1)-p-2, by omega, ?_, ?_⟩
      · change oddPrefixFn (s+1) s xs (2*((s+1)+s+1)-p-2)=_
        simp only [oddPrefixFn, if_neg (show ¬2*((s+1)+s+1)-p-2 ≤ 2*s by omega),
          show 2*((s+1)+s+1)-1-(2*((s+1)+s+1)-p-2)=p+1 by omega, hr, ↓reduceIte]
        omega
      · change oddPrefixFn (s+1) s xs (2*((s+1)+s+1)-p-2+1)=_
        simp only [oddPrefixFn, if_neg (show ¬2*((s+1)+s+1)-p-2+1 ≤ 2*s by omega),
          show 2*((s+1)+s+1)-1-(2*((s+1)+s+1)-p-2+1)=p by omega, hl, ↓reduceIte]
        omega
    simpa only [hsize] using hb

theorem critical_backward {s : Nat} (hs : 0 < s) : HasDirected (2*s+1) s true := by
  let w := BalancedConstruction.criticalWitness s hs
  have hb := w.balanced (by omega)
  apply directed_of_list (p := 2*s+1) (by omega) hb (by omega)
  · change (labelsFrom (2*(2*s+1)-1) (BalancedConstruction.critical s)).getD (2*s+1) 0=2*s+1
    rw [labelsFrom_getD _ (by omega)]
    dsimp [BalancedConstruction.critical]
    split <;> split <;> omega
  · change (labelsFrom (2*(2*s+1)-1) (BalancedConstruction.critical s)).getD (2*s+1+1) 0=2*s+1-1
    rw [labelsFrom_getD _ (by omega)]
    dsimp [BalancedConstruction.critical]
    split <;> split <;> omega

theorem seven_two : HasDirected 7 2 true := by
  apply directed_of_list (p := 11) (xs := [2,13,0,12,3,11,1,8,4,10,5,7,6,9]) <;> decide

/-- Complete oriented balanced family needed by the even cracked strip. -/
theorem minimum_backward {n s : Nat} (hs : 2 ≤ s) (hn : 2*s ≤ n)
    (hne : ¬(n=4 ∧ s=2)) : HasDirected n s true := by
  by_cases h₀ : n=2*s
  · have hs' : 2 ≤ s-1 := by omega
    have hc := central_backward hs'
    have hsize : 2*(s-1)+2=n := by omega
    rw [hsize] at hc
    have hr := directed_reverse (by omega) (by omega) hc
    have ha : n-1-(s-1)=s := by omega
    simpa only [ha] using hr
  · by_cases h₁ : n=2*s+1
    · subst n
      exact critical_backward (by omega)
    · by_cases h₂ : n=2*s+2
      · subst n
        exact central_backward hs
      · by_cases hs2 : s=2
        · subst s
          by_cases hn7 : n=7
          · subst n
            exact seven_two
          · have hc := critical_backward (s := 2) (by omega)
            have ht := directed_tail (n := n-5) (by omega : 2 < n-5) (by omega : 2 < 5) hc
            have he : n-5+5=n := by omega
            simpa only [he] using ht
        · have hc := backward_one (n := s+2) (by omega)
          have hr := directed_reverse (by omega) (by omega) hc
          have ha : s+2-1-1=s := by omega
          rw [ha] at hr
          have ht := directed_tail (n := n-(s+2)) (by omega : s < n-(s+2)) (by omega : s < s+2) hr
          have he : n-(s+2)+(s+2)=n := by omega
          simpa only [he] using ht

def topValue (n b y : Nat) : Nat := if y < b then b-1-y else 2*n+3*b+1-y

def rawFn (n b : Nat) (xs : List Nat) (w : Nat → Nat) (i : Nat) : Nat :=
  if i ≤ 2*n then 2*n-xs.getD i 0+b else topValue n b (w (i-(2*n+1)))

theorem topValue_range {n b y : Nat} (hb : 0 < b) (hy : y < 2*b) :
    (topValue n b y < b) ∨
      (2*n+b+2 ≤ topValue n b y ∧ topValue n b y ≤ 2*(n+b)+1) := by
  unfold topValue
  split <;> omega

theorem topValue_injective {n b y z : Nat} (hy : y < 2*b) (hz : z < 2*b)
    (he : topValue n b y = topValue n b z) : y=z := by
  unfold topValue at he
  split at he <;> split at he <;> omega

theorem topValue_surjective {n b y : Nat} (hb : 0 < b)
    (hy : y < b ∨ (2*n+b+2 ≤ y ∧ y ≤ 2*(n+b)+1)) :
    ∃ z, z < 2*b ∧ topValue n b z=y := by
  rcases hy with hlo | hhi
  · refine ⟨b-1-y, by omega, ?_⟩
    unfold topValue
    split <;> omega
  · refine ⟨2*n+3*b+1-y, by omega, ?_⟩
    unfold topValue
    split <;> omega

theorem topValue_delta {n b y z : Nat} (hb : 0 < b) (hy : y < 2*b) (hz : z < 2*b)
    (hc : Crosses (b-1) y z) :
    adiff (topValue n b y) (topValue n b z)=2*(n+b)+2-adiff y z := by
  unfold topValue adiff Crosses at *
  split <;> split <;> omega

theorem topValue_cross {n b y z : Nat} (hn : 0 < n) (hb : 0 < b)
    (hy : y < 2*b) (hz : z < 2*b) (hc : Crosses (b-1) y z) :
    Crosses (n+b-1) (topValue n b y) (topValue n b z) := by
  unfold topValue Crosses at *
  split <;> split <;> omega

section Raw
variable {n b s : Nat} {xs : List Nat} (w : BalancedFn b s)
  (hs : 2 ≤ s) (hb : 2*s ≤ b) (hsize : n=b+s-2) (hO : Odd n (b-2) xs)
include hs hb hsize hO
local notation "F" => rawFn n b xs w.f
local notation "R" => n+b
local notation "Q" => 2*R+1
local notation "H" => 2*n+b+1
local notation "D" => 2*n+2

theorem raw_prefix (i : Nat) (hi : i ≤ 2*n) : F i=2*n-xs.getD i 0+b := by
  simp only [rawFn, if_pos hi]

theorem raw_tail (i : Nat) : F (2*n+1+i)=topValue n b (w.f i) := by
  simp only [rawFn, if_neg (show ¬2*n+1+i ≤ 2*n by omega), Nat.add_sub_cancel_left]

theorem raw_prefix_range (i : Nat) (hi : i ≤ 2*n) : b ≤ F i ∧ F i ≤ 2*n+b := by
  rw [raw_prefix w hs hb hsize hO i hi]
  have hx := graceful_label_bound hO.1 (v := i) (by omega)
  omega

theorem raw_bound (i : Nat) (hi : i < Q) : F i ≤ Q ∧ F i ≠ H := by
  by_cases hp : i ≤ 2*n
  · have hr := raw_prefix_range w hs hb hsize hO i hp
    omega
  · have hx := w.vb (i-(2*n+1)) (by omega)
    have ht := topValue_range (n := n) (by omega : 0 < b) hx
    simp only [rawFn, if_neg hp]
    omega

theorem raw_injective (i j : Nat) (hi : i < Q) (hj : j < Q) (he : F i=F j) : i=j := by
  by_cases hip : i ≤ 2*n <;> by_cases hjp : j ≤ 2*n
  · rw [raw_prefix w hs hb hsize hO i hip, raw_prefix w hs hb hsize hO j hjp] at he
    have hi' := graceful_label_bound hO.1 (v := i) (by omega)
    have hj' := graceful_label_bound hO.1 (v := j) (by omega)
    exact Subdivision.graceful_label_injective hO.1 (by omega) (by omega) (by omega)
  · have hr := raw_prefix_range w hs hb hsize hO i hip
    have hx := w.vb (j-(2*n+1)) (by omega)
    have ht := topValue_range (n := n) (by omega : 0 < b) hx
    simp only [rawFn, if_pos hip, if_neg hjp] at he hr
    omega
  · have hr := raw_prefix_range w hs hb hsize hO j hjp
    have hx := w.vb (i-(2*n+1)) (by omega)
    have ht := topValue_range (n := n) (by omega : 0 < b) hx
    simp only [rawFn, if_neg hip, if_pos hjp] at he hr
    omega
  · simp only [rawFn, if_neg hip, if_neg hjp] at he
    have hi' := w.vb (i-(2*n+1)) (by omega)
    have hj' := w.vb (j-(2*n+1)) (by omega)
    have hv := topValue_injective hi' hj' he
    have hij := w.vi (i-(2*n+1)) (j-(2*n+1)) (by omega) (by omega) hv
    omega

theorem raw_surjective (y : Nat) (hy : y ≤ Q) (hne : y ≠ H) :
    ∃ i, i < Q ∧ F i=y := by
  by_cases hm : b ≤ y ∧ y ≤ 2*n+b
  · obtain ⟨i, hi, hiy⟩ := graceful_label_coverage hO.1 (x := 2*n+b-y) (by omega)
    refine ⟨i, by omega, ?_⟩
    rw [raw_prefix w hs hb hsize hO i (by omega), hiy]
    omega
  · obtain ⟨z, hz, hzy⟩ := topValue_surjective (n := n) (b := b) (by omega) (by omega : y < b ∨ (2*n+b+2 ≤ y ∧ y ≤ Q))
    obtain ⟨i, hi, hiz⟩ := w.vs z hz
    refine ⟨2*n+1+i, by omega, ?_⟩
    rw [raw_tail w hs hb hsize hO, hiz, hzy]

theorem raw_prefix_delta (e : Nat) (he : e < 2*n) :
    pathDelta F e=edgeDiff (2*n) xs e := by
  have hb₀ := graceful_label_bound hO.1 (v := e) (by omega)
  have hb₁ := graceful_label_bound hO.1 (v := e+1) (by omega)
  simp only [pathDelta]
  rw [raw_prefix w hs hb hsize hO e (by omega), raw_prefix w hs hb hsize hO (e+1) (by omega),
    adiff_add, adiff_complement (by omega) (by omega), path_edge xs he]

theorem raw_bridge_delta : pathDelta F (2*n)=2*n+1 := by
  have hlast : xs.getD (2*n) 0=n-(b-2) := hO.2.2.2
  have hfirst := w.first
  simp only [pathDelta]
  rw [raw_prefix w hs hb hsize hO (2*n) (by omega)]
  have ht := raw_tail w hs hb hsize hO 0
  simp only [Nat.add_zero] at ht
  rw [ht, hlast, hfirst]
  unfold topValue adiff
  split <;> omega

theorem raw_tail_delta (e : Nat) (he : 2*n < e) (heq : e < Q-1) :
    pathDelta F e=Q+1-pathDelta w.f (e-(2*n+1)) := by
  have hi : e-(2*n+1) < 2*b-1 := by omega
  have h₀ : e=(2*n+1)+(e-(2*n+1)) := by omega
  have h₁ : e+1=(2*n+1)+(e-(2*n+1)+1) := by omega
  have hv₀ := w.vb (e-(2*n+1)) (by omega)
  have hv₁ := w.vb (e-(2*n+1)+1) (by omega)
  change adiff (F e) (F (e+1))=Q+1-pathDelta w.f (e-(2*n+1))
  have hf₀ : F e=topValue n b (w.f (e-(2*n+1))) := by
    simp only [rawFn, if_neg (show ¬e ≤ 2*n by omega)]
  have hf₁ : F (e+1)=topValue n b (w.f (e-(2*n+1)+1)) := by
    simp only [rawFn, if_neg (show ¬e+1 ≤ 2*n by omega), show e+1-(2*n+1)=e-(2*n+1)+1 by omega]
  rw [hf₀, hf₁]
  exact topValue_delta (by omega) hv₀ hv₁ (w.cross _ hi)

theorem raw_edge_cases (e : Nat) (he : e < Q-1) :
    (e < 2*n ∧ pathDelta F e=edgeDiff (2*n) xs e ∧ 1 ≤ pathDelta F e ∧ pathDelta F e ≤ 2*n) ∨
    (e=2*n ∧ pathDelta F e=2*n+1) ∨
    (2*n < e ∧ pathDelta F e=Q+1-pathDelta w.f (e-(2*n+1)) ∧
      2*n+3 ≤ pathDelta F e ∧ pathDelta F e ≤ Q) := by
  by_cases hp : e < 2*n
  · have hd := raw_prefix_delta w hs hb hsize hO e hp
    have hr := Subdivision.graceful_edge_bound hO.1 (e := e) (by omega)
    exact Or.inl ⟨hp, hd, by omega, by omega⟩
  · by_cases hbr : e=2*n
    · exact Or.inr (Or.inl ⟨hbr, by rw [hbr, raw_bridge_delta w hs hb hsize hO]⟩)
    · have hd := raw_tail_delta w hs hb hsize hO e (by omega) he
      have hr := w.eb (e-(2*n+1)) (by omega)
      exact Or.inr (Or.inr ⟨by omega, hd, by omega, by omega⟩)

theorem raw_eb (e : Nat) (he : e < Q-1) :
    1 ≤ pathDelta F e ∧ pathDelta F e ≤ Q ∧ pathDelta F e ≠ D := by
  have := raw_edge_cases w hs hb hsize hO e he
  omega

theorem raw_ei (e d : Nat) (he : e < Q-1) (hd : d < Q-1)
    (heq : pathDelta F e=pathDelta F d) : e=d := by
  rcases raw_edge_cases w hs hb hsize hO e he with ⟨hep, hef, hel, heu⟩ | ⟨hec, hef⟩ | ⟨het, hef, hel, heu⟩ <;>
    rcases raw_edge_cases w hs hb hsize hO d hd with ⟨hdp, hdf, hdl, hdu⟩ | ⟨hdc, hdf⟩ | ⟨hdt, hdf, hdl, hdu⟩ <;> try omega
  · exact Subdivision.graceful_edge_injective hO.1 (by omega) (by omega) (by omega)
  · have hbe := w.eb (e-(2*n+1)) (by omega)
    have hbd := w.eb (d-(2*n+1)) (by omega)
    have hh := w.ei (e-(2*n+1)) (d-(2*n+1)) (by omega) (by omega) (by omega)
    omega

theorem raw_es (y : Nat) (hy₀ : 1 ≤ y) (hy : y ≤ Q) (hne : y ≠ D) :
    ∃ e, e < Q-1 ∧ pathDelta F e=y := by
  by_cases hlo : y ≤ 2*n
  · obtain ⟨e, he, hey⟩ := graceful_edges_coverage hO.1 (d := y) hy₀ (by omega)
    refine ⟨e, by omega, ?_⟩
    rw [raw_prefix_delta w hs hb hsize hO e (by omega), hey]
  · by_cases hbr : y=2*n+1
    · exact ⟨2*n, by omega, by rw [raw_bridge_delta w hs hb hsize hO, hbr]⟩
    · obtain ⟨p, hp, hpy⟩ := w.es (Q+1-y) (by omega) (by omega)
      refine ⟨2*n+1+p, by omega, ?_⟩
      rw [raw_tail_delta w hs hb hsize hO _ (by omega) (by omega), Nat.add_sub_cancel_left, hpy]
      omega

theorem raw_cross (e : Nat) (he : e < Q-1) : Crosses (R-1) (F e) (F (e+1)) := by
  by_cases hp : e < 2*n
  · have hc := hO.2.1 e (List.mem_range.mpr (by omega))
    rw [path_parent hp] at hc
    have hv₀ := graceful_label_bound hO.1 (v := e) (by omega)
    have hv₁ := graceful_label_bound hO.1 (v := e+1) (by omega)
    rw [raw_prefix w hs hb hsize hO e (by omega), raw_prefix w hs hb hsize hO (e+1) (by omega)]
    dsimp [Crosses] at *
    omega
  · by_cases hb' : e=2*n
    · subst e
      have hlast : xs.getD (2*n) 0=n-(b-2) := hO.2.2.2
      rw [raw_prefix w hs hb hsize hO _ (by omega)]
      have ht := raw_tail w hs hb hsize hO 0
      simp only [Nat.add_zero] at ht
      rw [ht, hlast, w.first]
      unfold topValue Crosses
      split <;> omega
    · have hi : e-(2*n+1) < 2*b-1 := by omega
      have h₀ : F e=topValue n b (w.f (e-(2*n+1))) := by simp [rawFn, show ¬e ≤ 2*n by omega]
      have h₁ : F (e+1)=topValue n b (w.f (e-(2*n+1)+1)) := by
        simp only [rawFn, if_neg (show ¬e+1 ≤ 2*n by omega), show e+1-(2*n+1)=e-(2*n+1)+1 by omega]
      rw [h₀, h₁]
      exact topValue_cross (by omega) (by omega) (w.vb _ (by omega)) (w.vb _ (by omega)) (w.cross _ hi)

theorem raw_first : F 0=D := by
  rw [raw_prefix w hs hb hsize hO 0 (by omega), hO.2.2.1]
  omega

theorem raw_last : F (Q-1)=R+2*b-1 := by
  have hi : Q-1=2*n+1+(2*b-1) := by omega
  rw [hi, raw_tail w hs hb hsize hO, w.last]
  unfold topValue
  split <;> omega

end Raw

def reverseInitialVertex (p i : Nat) : Nat := if i ≤ p then p-i else i
def reverseInitialEdge (p e : Nat) : Nat := if e < p then p-1-e else e

theorem reverseInitialVertex_bound {p q i : Nat} (hp : p < q) (hi : i < q) :
    reverseInitialVertex p i < q := by
  unfold reverseInitialVertex
  split <;> omega

theorem reverseInitialVertex_involutive (p i : Nat) :
    reverseInitialVertex p (reverseInitialVertex p i)=i := by
  unfold reverseInitialVertex
  split <;> (try split) <;> omega

theorem reverseInitialVertex_injective {p i j : Nat}
    (he : reverseInitialVertex p i=reverseInitialVertex p j) : i=j := by
  have h := congrArg (reverseInitialVertex p) he
  simpa only [reverseInitialVertex_involutive] using h

theorem reverseInitialEdge_bound {p q e : Nat} (hp : p < q) (he : e < q) :
    reverseInitialEdge p e < q := by
  unfold reverseInitialEdge
  split <;> omega

theorem reverseInitialEdge_involutive (p e : Nat) :
    reverseInitialEdge p (reverseInitialEdge p e)=e := by
  unfold reverseInitialEdge
  split <;> (try split) <;> omega

theorem reverseInitialEdge_injective {p e d : Nat}
    (he : reverseInitialEdge p e=reverseInitialEdge p d) : e=d := by
  have h := congrArg (reverseInitialEdge p) he
  simpa only [reverseInitialEdge_involutive] using h

theorem reverseInitialEdge_eq (p e : Nat) : reverseInitialEdge p e=p ↔ e=p := by
  unfold reverseInitialEdge
  split <;> omega

def reverseInitialFn (p : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  f (reverseInitialVertex p i)

theorem reverseInitial_delta {p d : Nat} {f : Nat → Nat}
    (hfirst : f 0=d) (hright : f (p+1)=0) (e : Nat) :
    pathDelta (reverseInitialFn p f) e=
      if e=p then d else pathDelta f (reverseInitialEdge p e) := by
  by_cases hlo : e < p
  · have h₀ : reverseInitialVertex p e=reverseInitialEdge p e+1 := by
      unfold reverseInitialVertex reverseInitialEdge
      split <;> (try split) <;> omega
    have h₁ : reverseInitialVertex p (e+1)=reverseInitialEdge p e := by
      unfold reverseInitialVertex reverseInitialEdge
      split <;> (try split) <;> omega
    simp only [pathDelta, reverseInitialFn, h₀, h₁, if_neg (show e ≠ p by omega), adiff_comm]
  · by_cases heq : e=p
    · subst e
      simp [pathDelta, reverseInitialFn, reverseInitialVertex, show ¬p+1 ≤ p by omega, hfirst, hright, adiff]
    · have h₀ : reverseInitialVertex p e=e := by simp [reverseInitialVertex, show ¬e ≤ p by omega]
      have h₁ : reverseInitialVertex p (e+1)=e+1 := by simp [reverseInitialVertex, show ¬e+1 ≤ p by omega]
      simp only [pathDelta, reverseInitialFn, h₀, h₁, if_neg heq, reverseInitialEdge, if_neg hlo]

section FinalCracked
variable {n b s j : Nat} {xs : List Nat} (w : BalancedFn b s)
  (hs : 2 ≤ s) (hb : 2*s ≤ b) (hsize : n=b+s-2) (hO : Odd n (b-2) xs)
  (hj : j < 2*b-1) (hleft : w.f j=b) (hright : w.f (j+1)=b-1)
include hs hb hsize hO hj hleft hright
local notation "R" => n+b
local notation "Q" => 2*R+1
local notation "D" => 2*n+2
local notation "P" => 2*n+1+j
local notation "F" => rawFn n b xs w.f
local notation "G" => reverseInitialFn P F

theorem raw_maximum_left : F P=Q := by
  rw [raw_tail w hs hb hsize hO, hleft]
  simp only [topValue, Nat.lt_irrefl, ↓reduceIte]
  omega

theorem raw_maximum_right : F (P+1)=0 := by
  have hi : P+1=2*n+1+(j+1) := by omega
  rw [hi, raw_tail w hs hb hsize hO, hright]
  simp [topValue, show b-1 < b by omega]

theorem raw_maximum_delta : pathDelta F P=Q := by
  simp only [pathDelta, raw_maximum_left w hs hb hsize hO hj hleft hright,
    raw_maximum_right w hs hb hsize hO hj hleft hright, adiff]
  omega

theorem final_delta (e : Nat) : pathDelta G e=
    if e=P then D else pathDelta F (reverseInitialEdge P e) :=
  reverseInitial_delta (raw_first w hs hb hsize hO)
    (raw_maximum_right w hs hb hsize hO hj hleft hright) e

theorem final_bound (i : Nat) (hi : i < Q) : G i ≤ Q ∧ G i ≠ Q-b := by
  have hv := raw_bound w hs hb hsize hO (reverseInitialVertex P i)
    (reverseInitialVertex_bound (by omega) hi)
  change F (reverseInitialVertex P i) ≤ Q ∧ F (reverseInitialVertex P i) ≠ Q-b
  have hh : Q-b=2*n+b+1 := by omega
  simpa only [hh] using hv

theorem final_injective (i l : Nat) (hi : i < Q) (hl : l < Q) (he : G i=G l) : i=l := by
  apply reverseInitialVertex_injective (p := P)
  exact raw_injective w hs hb hsize hO _ _
    (reverseInitialVertex_bound (by omega) hi) (reverseInitialVertex_bound (by omega) hl) he

theorem final_surjective (y : Nat) (hy : y ≤ Q) (hne : y ≠ Q-b) :
    ∃ i, i < Q ∧ G i=y := by
  obtain ⟨i, hi, hiy⟩ := raw_surjective w hs hb hsize hO y hy (by omega)
  refine ⟨reverseInitialVertex P i, reverseInitialVertex_bound (by omega) hi, ?_⟩
  simpa only [reverseInitialFn, reverseInitialVertex_involutive] using hiy

theorem final_nonseam_range (e : Nat) (he : e < Q-1) (hne : e ≠ P) :
    1 ≤ pathDelta F (reverseInitialEdge P e) ∧ pathDelta F (reverseInitialEdge P e) < Q := by
  have hi := reverseInitialEdge_bound (p := P) (by omega : P < Q-1) he
  have hr := raw_eb w hs hb hsize hO _ hi
  have hm := raw_maximum_delta w hs hb hsize hO hj hleft hright
  have hn : pathDelta F (reverseInitialEdge P e) ≠ Q := by
    intro heq
    have hidx := raw_ei w hs hb hsize hO _ P hi (by omega) (by omega)
    have ht := (reverseInitialEdge_eq P e).mp hidx
    exact hne ht
  omega

theorem final_eb (e : Nat) (he : e < Q-1) :
    1 ≤ pathDelta G e ∧ pathDelta G e ≤ Q-1 := by
  rw [final_delta w hs hb hsize hO hj hleft hright]
  by_cases hm : e=P
  · rw [if_pos hm]
    omega
  · rw [if_neg hm]
    have := final_nonseam_range w hs hb hsize hO hj hleft hright e he hm
    omega

theorem final_ei (e d : Nat) (he : e < Q-1) (hd : d < Q-1)
    (heq : pathDelta G e=pathDelta G d) : e=d := by
  rw [final_delta w hs hb hsize hO hj hleft hright,
    final_delta w hs hb hsize hO hj hleft hright] at heq
  by_cases hep : e=P <;> by_cases hdp : d=P
  · omega
  · rw [if_pos hep, if_neg hdp] at heq
    have hr := raw_eb w hs hb hsize hO _ (reverseInitialEdge_bound (by omega : P < Q-1) hd)
    omega
  · rw [if_neg hep, if_pos hdp] at heq
    have hr := raw_eb w hs hb hsize hO _ (reverseInitialEdge_bound (by omega : P < Q-1) he)
    omega
  · rw [if_neg hep, if_neg hdp] at heq
    have hidx := raw_ei w hs hb hsize hO _ _
      (reverseInitialEdge_bound (by omega : P < Q-1) he)
      (reverseInitialEdge_bound (by omega : P < Q-1) hd) heq
    exact reverseInitialEdge_injective hidx

theorem final_es (y : Nat) (hy₀ : 1 ≤ y) (hy : y ≤ Q-1) :
    ∃ e, e < Q-1 ∧ pathDelta G e=y := by
  by_cases hD : y=D
  · refine ⟨P, by omega, ?_⟩
    rw [final_delta w hs hb hsize hO hj hleft hright, if_pos rfl, hD]
  · obtain ⟨e, he, hey⟩ := raw_es w hs hb hsize hO y hy₀ (by omega) hD
    have hne : reverseInitialEdge P e ≠ P := by
      intro h
      have heP := (reverseInitialEdge_eq P e).mp h
      have hm := raw_maximum_delta w hs hb hsize hO hj hleft hright
      rw [heP] at hey
      omega
    refine ⟨reverseInitialEdge P e, reverseInitialEdge_bound (by omega) he, ?_⟩
    rw [final_delta w hs hb hsize hO hj hleft hright,
      if_neg hne, reverseInitialEdge_involutive, hey]

theorem final_cross (e : Nat) (he : e < Q-1) : Crosses (R-1) (G e) (G (e+1)) := by
  by_cases hlo : e < P
  · have h₀ : reverseInitialVertex P e=reverseInitialEdge P e+1 := by
      unfold reverseInitialVertex reverseInitialEdge
      split <;> (try split) <;> omega
    have h₁ : reverseInitialVertex P (e+1)=reverseInitialEdge P e := by
      unfold reverseInitialVertex reverseInitialEdge
      split <;> (try split) <;> omega
    have hc := raw_cross w hs hb hsize hO (reverseInitialEdge P e)
      (reverseInitialEdge_bound (by omega) he)
    simp only [reverseInitialFn, h₀, h₁]
    unfold Crosses at *
    omega
  · by_cases heP : e=P
    · subst e
      have h₀ := raw_first w hs hb hsize hO
      have h₁ := raw_maximum_right w hs hb hsize hO hj hleft hright
      simp only [reverseInitialFn, reverseInitialVertex, Nat.le_refl, ↓reduceIte, Nat.sub_self,
        if_neg (show ¬P+1 ≤ P by omega), h₀, h₁]
      unfold Crosses
      omega
    · have h₀ : reverseInitialVertex P e=e := by simp [reverseInitialVertex, show ¬e ≤ P by omega]
      have h₁ : reverseInitialVertex P (e+1)=e+1 := by simp [reverseInitialVertex, show ¬e+1 ≤ P by omega]
      simp only [reverseInitialFn, h₀, h₁]
      exact raw_cross w hs hb hsize hO e he

theorem final_cracked : Cracked R b 1 G where
  vb := final_bound w hs hb hsize hO hj hleft hright
  vi := final_injective w hs hb hsize hO hj hleft hright
  vs := final_surjective w hs hb hsize hO hj hleft hright
  eb := final_eb w hs hb hsize hO hj hleft hright
  ei := final_ei w hs hb hsize hO hj hleft hright
  es := final_es w hs hb hsize hO hj hleft hright
  cross := final_cross w hs hb hsize hO hj hleft hright
  first := by
    simp only [reverseInitialFn, reverseInitialVertex, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact raw_maximum_left w hs hb hsize hO hj hleft hright
  last := by
    simp only [reverseInitialFn, reverseInitialVertex, if_neg (show ¬Q-1 ≤ P by omega)]
    exact raw_last w hs hb hsize hO

end FinalCracked

theorem has_cracked_even {b x : Nat} (hx : 1 ≤ x) (hb : 2*x+2 ≤ b)
    (hne : ¬(b=4 ∧ x=1)) :
    ∃ f, Cracked (2*b-1+x) b 1 f := by
  have hns : ¬(b=4 ∧ x+1=2) := by omega
  obtain ⟨w, j, hj, hleft, hright⟩ := minimum_backward (n := b) (s := x+1) (by omega) (by omega) hns
  simp only [↓reduceIte] at hleft hright
  let n := b+x-1
  obtain ⟨xs, hO⟩ := hasOdd n (b-2) (by dsimp [n]; omega)
    (by dsimp [n]; omega) (by dsimp [n]; omega)
  have hsize : n=b+(x+1)-2 := by dsimp [n]; omega
  have hc := final_cracked w (by omega) (by omega) hsize hO hj hleft hright
  have hr : n+b=2*b-1+x := by dsimp [n]; omega
  exact ⟨_, by simpa only [hr] using hc⟩

set_option maxRecDepth 10000 in
theorem exceptional_hole : HasHole 11 8 := by
  refine ⟨[11,12,10,13,9,14,8,15,6,16,4,18,7,20,5,21,3,22,2,23,1,24,0,17], ?_⟩
  decide

/-- The complete even near-critical strip, including x=0 and the unique
finite exception. The proof constructs the actual list and its difference
permutation through the checked cracked-path transfer. -/
theorem hasHole_near_even (b x : Nat) (hb : 2*x+2 ≤ b) :
    HasHole (3*b-2+x) (2*b) := by
  by_cases hx : x=0
  · subst x
    have h := hasHole_critical (2*b) (by omega)
    have hm : 3*(2*b)/2-2=3*b-2 := by omega
    simpa only [hm, Nat.add_zero] using h
  · by_cases hspecial : b=4 ∧ x=1
    · rcases hspecial with ⟨rfl, rfl⟩
      exact exceptional_hole
    · obtain ⟨f, hf⟩ := has_cracked_even (by omega) hb hspecial
      have hp := crackedToHole_correct (by omega : 1 ≤ b) (by omega : 1 ≤ 1)
        (by omega : 2*b ≤ (2*b-1+x)+1) hf
      have hm : (2*b-1+x)+b-1=3*b-2+x := by omega
      have hh : 2*b+1-1=2*b := by omega
      exact ⟨_, by simpa only [hm, hh] using hp⟩

end Spider.Paths.EvenNear
