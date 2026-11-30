import Spider.PathReverse
import Spider.OddPaths
import Spider.Central

/-!
# Every vertex of every path admits zero

Odd lengths use the controlled positions in balanced alpha paths.  Even
lengths use the controlled odd family, a genuine reindexing of the two-arm
central construction, and a separate formula for the remaining near-center
case.  The single eight-edge exception is a direct kernel-checked witness.
Reversing the path then supplies the other half of its vertices.
-/

namespace Spider.Paths

/-- The uniform odd construction retains its zero and adjacent maximum. -/
theorem controlled_odd (n u : Nat) (hnu : 2*u<n) :
    ∃ xs, Odd n u xs ∧ xs.getD (2*u) 0=0 ∧
      (0<u → xs.getD (2*u-1) 0=2*n) := by
  obtain ⟨xs, hb⟩ := hasBalanced (n-u) (n-u-u-1) (by omega) (by omega)
  have hu : u+1≤n-u := by omega
  have ho := odd_of_balanced (u := u) (t := n-u) hu hb
  have hz : (labelsFrom (2*(u+(n-u))) (oddFn u (n-u) xs)).getD (2*u) 0=0 := by
    rw [labelsFrom_getD _ (by omega)]
    exact oddFn_prefix_end hu
  have hm : 0<u →
      (labelsFrom (2*(u+(n-u))) (oddFn u (n-u) xs)).getD (2*u-1) 0=2*(u+(n-u)) := by
    intro hu0
    rw [labelsFrom_getD _ (by omega)]
    have hi : 2*u-1≤2*u := by omega
    have hp : (2*u-1)%2≠0 := by omega
    simp only [oddFn, if_pos hi, if_neg hp]
    omega
  have hsum : u+(n-u)=n := by omega
  rw [hsum] at ho hz hm
  exact ⟨_, ho, hz, hm⟩

theorem odd_length_zero_half (m v : Nat) (hm : 0<m) (hv : 2*v≤2*m-1) :
    ZeroAt 1 (2*m-1) v := by
  obtain ⟨xs, hb, hz, hmax⟩ := hasBalanced_with_anchors m (v/2) hm (by omega)
  apply zeroAt_of_zero_or_max hb.1 (by simp; omega)
  by_cases he : v%2=0
  · left
    have h := hz (by omega)
    have hi : 2*(v/2)=v := by omega
    simpa only [hi] using h
  · right
    have h := hmax (by omega)
    have hi : 2*(v/2)+1=v := by omega
    simpa only [hi, Nat.one_mul] using h

def centerIndex (n i : Nat) : Nat := if i≤n then n-i else i
def centerEdge (n e : Nat) : Nat := if e<n then n-1-e else e

theorem centerIndex_bound {n i : Nat} (hi : i≤2*n) : centerIndex n i≤2*n := by
  unfold centerIndex
  split <;> omega

theorem centerIndex_involutive (n i : Nat) : centerIndex n (centerIndex n i)=i := by
  unfold centerIndex
  split <;> (try split) <;> omega

theorem centerEdge_bound {n e : Nat} (he : e<2*n) : centerEdge n e<2*n := by
  unfold centerEdge
  split <;> omega

theorem centerEdge_involutive (n e : Nat) : centerEdge n (centerEdge n e)=e := by
  unfold centerEdge
  split <;> (try split) <;> omega

theorem center_edge {n e : Nat} (xs : List Nat) (_hn : 0<n) (he : e<2*n) :
    adiff (xs.getD (centerIndex n e) 0) (xs.getD (centerIndex n (e+1)) 0) =
      edgeDiff n xs (centerEdge n e) := by
  by_cases hel : e<n
  · have he0 : e≤n := by omega
    have he1 : e+1≤n := by omega
    have hd : n-1-e<n := by omega
    simp only [centerIndex, if_pos he0, if_pos he1, centerEdge, if_pos hel]
    rw [path_edge xs hd]
    have h0 : n-(e+1)=n-1-e := by omega
    have h1 : n-1-e+1=n-e := by omega
    rw [h0, h1]
    exact adiff_comm _ _
  · rw [centerEdge, if_neg hel]
    by_cases hen : e=n
    · subst e
      have hi : ¬n+1≤n := by omega
      simp [centerIndex, hi, edgeDiff, parent]
    · have he0 : ¬e≤n := by omega
      have he1 : ¬e+1≤n := by omega
      have hm := block_mod (a := 1) (l := n) (r := e-n) (by omega)
      simp only [Nat.one_mul] at hm
      have her : n+(e-n)=e := by omega
      rw [her] at hm
      have hne : e-n≠0 := by omega
      simp [centerIndex, he0, he1, edgeDiff, parent, hm, hne]

def centerPath (n : Nat) (xs : List Nat) : List Nat :=
  labelsFrom (2*n) (fun i => xs.getD (centerIndex n i) 0)

theorem centerPath_graceful {n : Nat} {xs : List Nat}
    (hn : 0<n) (hg : Graceful 2 n xs) : Graceful 1 (2*n) (centerPath n xs) := by
  unfold centerPath
  have hc := graceful_of_bijections 1 (2*n) (fun i => xs.getD (centerIndex n i) 0)
  simp only [Nat.one_mul] at hc
  apply hc
  · intro i hi
    exact graceful_label_bound hg (centerIndex_bound hi)
  · intro i j hi hj hij
    have h := graceful_label_injective hg (centerIndex_bound hi) (centerIndex_bound hj) hij
    have hh := congrArg (centerIndex n) h
    simpa only [centerIndex_involutive] using hh
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := graceful_label_coverage hg hy
    refine ⟨centerIndex n i, centerIndex_bound hi, ?_⟩
    rw [centerIndex_involutive]
    exact hiy
  · intro e he
    rw [path_parent he, center_edge xs hn he]
    exact graceful_edge_bound hg (centerEdge_bound he)
  · intro e d he hd hed
    rw [path_parent he, path_parent hd, center_edge xs hn he, center_edge xs hn hd] at hed
    have h := graceful_edge_injective hg (centerEdge_bound he) (centerEdge_bound hd) hed
    have hh := congrArg (centerEdge n) h
    simpa only [centerEdge_involutive] using hh
  · intro y hy0 hy
    obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage hg hy0 hy
    refine ⟨centerEdge n d, centerEdge_bound hd, ?_⟩
    rw [path_parent (centerEdge_bound hd), center_edge xs hn (centerEdge_bound hd),
      centerEdge_involutive]
    exact hdy

theorem even_center_zero (n : Nat) (hn : 0<n) : ZeroAt 1 (2*n) n := by
  refine ⟨centerPath n (Central.labels 2 n),
    centerPath_graceful hn (Central.central_graceful 2 n hn), ?_⟩
  unfold centerPath
  rw [labelsFrom_getD _ (by omega)]
  simp only [centerIndex, Nat.le_refl, if_true, Nat.sub_self]
  exact Central.central_zero 2 n

def boundaryFn (t : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i<2*t then
    if i%2=0 then 3*t+1+i/2 else t-1-i/2
  else 3*t-xs.getD (i-2*t) 0

section Boundary

variable {t : Nat} {xs : List Nat} (ht : 0<t) (ho : Odd t (t-1) xs)

include ht ho in
theorem boundary_bound {i : Nat} (hi : i≤4*t) : boundaryFn t xs i≤4*t := by
  unfold boundaryFn
  split
  · split <;> omega
  · have hb := graceful_label_bound ho.1 (v := i-2*t) (by simp; omega)
    simp only [Nat.one_mul] at hb
    omega

include ht ho in
theorem boundary_injective {i j : Nat} (hi : i≤4*t) (hj : j≤4*t)
    (hij : boundaryFn t xs i=boundaryFn t xs j) : i=j := by
  by_cases hip : i<2*t
  · by_cases hjp : j<2*t
    · simp only [boundaryFn, if_pos hip, if_pos hjp] at hij
      split at hij <;> split at hij <;> omega
    · have hb := graceful_label_bound ho.1 (v := j-2*t) (by simp; omega)
      simp only [Nat.one_mul] at hb
      simp only [boundaryFn, if_pos hip, if_neg hjp] at hij
      split at hij <;> omega
  · by_cases hjp : j<2*t
    · have hb := graceful_label_bound ho.1 (v := i-2*t) (by simp; omega)
      simp only [Nat.one_mul] at hb
      simp only [boundaryFn, if_neg hip, if_pos hjp] at hij
      split at hij <;> omega
    · have h0 := graceful_label_bound ho.1 (v := i-2*t) (by simp; omega)
      have h1 := graceful_label_bound ho.1 (v := j-2*t) (by simp; omega)
      simp only [Nat.one_mul] at h0 h1
      simp only [boundaryFn, if_neg hip, if_neg hjp] at hij
      have heq : xs.getD (i-2*t) 0=xs.getD (j-2*t) 0 := by omega
      have hv := graceful_label_injective ho.1 (by simp; omega) (by simp; omega) heq
      omega

include ht ho in
theorem boundary_surjective {x : Nat} (hx : x≤4*t) :
    ∃ i, i≤4*t ∧ boundaryFn t xs i=x := by
  by_cases hlo : x<t
  · refine ⟨2*(t-1-x)+1, by omega, ?_⟩
    have hi : 2*(t-1-x)+1<2*t := by omega
    have hp : (2*(t-1-x)+1)%2≠0 := by omega
    simp only [boundaryFn, if_pos hi, if_neg hp]
    omega
  · by_cases hhi : 3*t<x
    · refine ⟨2*(x-3*t-1), by omega, ?_⟩
      have hi : 2*(x-3*t-1)<2*t := by omega
      have hp : (2*(x-3*t-1))%2=0 := by omega
      simp only [boundaryFn, if_pos hi, if_pos hp]
      omega
    · obtain ⟨i, hi, hix⟩ := graceful_label_coverage ho.1 (x := 3*t-x) (by simp; omega)
      simp only [Nat.one_mul] at hi
      refine ⟨2*t+i, by omega, ?_⟩
      have hp : ¬2*t+i<2*t := by omega
      have heq : 2*t+i-2*t=i := by omega
      simp only [boundaryFn, if_neg hp, heq, hix]
      omega

include ht ho in
theorem boundary_difference {e : Nat} (he : e<4*t) :
    adiff (boundaryFn t xs e) (boundaryFn t xs (e+1)) =
      if e<2*t-1 then 2*t+2+e
      else if e=2*t-1 then 2*t+1 else edgeDiff (2*t) xs (e-2*t) := by
  by_cases hep : e<2*t-1
  · have he0 : e<2*t := by omega
    have he1 : e+1<2*t := by omega
    simp only [boundaryFn, if_pos he0, if_pos he1, if_pos hep]
    unfold adiff
    split <;> split <;> omega
  · by_cases heq : e=2*t-1
    · subst e
      have he0 : 2*t-1<2*t := by omega
      have he1 : ¬2*t-1+1<2*t := by omega
      have hp : (2*t-1)%2≠0 := by omega
      have hz : 2*t-1+1-2*t=0 := by omega
      simp only [boundaryFn, if_pos he0, if_neg he1, if_neg hp, hz,
        ho.2.2.1, Nat.lt_irrefl, if_false, if_true]
      unfold adiff
      omega
    · have he0 : ¬e<2*t := by omega
      have he1 : ¬e+1<2*t := by omega
      have hd : e-2*t<2*t := by omega
      have hj : e+1-2*t=(e-2*t)+1 := by omega
      have h0 := graceful_label_bound ho.1 (v := e-2*t) (by simp; omega)
      have h1 := graceful_label_bound ho.1 (v := (e-2*t)+1) (by simp; omega)
      simp only [Nat.one_mul] at h0 h1
      simp only [boundaryFn, if_neg he0, if_neg he1, if_neg hep, if_neg heq, hj]
      rw [path_edge xs hd]
      exact adiff_complement (by omega) (by omega)

include ht ho in
theorem boundary_graceful : Graceful 1 (4*t) (labelsFrom (4*t) (boundaryFn t xs)) := by
  have hc := graceful_of_bijections 1 (4*t) (boundaryFn t xs)
  simp only [Nat.one_mul] at hc
  apply hc
  · intro i hi
    exact boundary_bound ht ho hi
  · intro i j hi hj hij
    exact boundary_injective ht ho hi hj hij
  · intro y hy
    exact boundary_surjective ht ho hy
  · intro e he
    rw [path_parent he, boundary_difference ht ho he]
    by_cases hep : e<2*t-1
    · rw [if_pos hep]
      omega
    · rw [if_neg hep]
      by_cases heq : e=2*t-1
      · rw [if_pos heq]
        omega
      · rw [if_neg heq]
        have hb := graceful_edge_bound ho.1 (e := e-2*t) (by simp; omega)
        simp only [Nat.one_mul] at hb
        omega
  · intro e d he hd hed
    rw [path_parent he, path_parent hd,
      boundary_difference ht ho he, boundary_difference ht ho hd] at hed
    by_cases hep : e<2*t-1
    · by_cases hdp : d<2*t-1
      · simp only [if_pos hep, if_pos hdp] at hed
        omega
      · simp only [if_pos hep, if_neg hdp] at hed
        by_cases hdq : d=2*t-1
        · rw [if_pos hdq] at hed
          omega
        · rw [if_neg hdq] at hed
          have hb := graceful_edge_bound ho.1 (e := d-2*t) (by simp; omega)
          simp only [Nat.one_mul] at hb
          omega
    · by_cases hdp : d<2*t-1
      · simp only [if_neg hep, if_pos hdp] at hed
        by_cases heq : e=2*t-1
        · rw [if_pos heq] at hed
          omega
        · rw [if_neg heq] at hed
          have hb := graceful_edge_bound ho.1 (e := e-2*t) (by simp; omega)
          simp only [Nat.one_mul] at hb
          omega
      · simp only [if_neg hep, if_neg hdp] at hed
        by_cases heq : e=2*t-1
        · rw [if_pos heq] at hed
          by_cases hdq : d=2*t-1
          · omega
          · rw [if_neg hdq] at hed
            have hb := graceful_edge_bound ho.1 (e := d-2*t) (by simp; omega)
            simp only [Nat.one_mul] at hb
            omega
        · rw [if_neg heq] at hed
          by_cases hdq : d=2*t-1
          · rw [if_pos hdq] at hed
            have hb := graceful_edge_bound ho.1 (e := e-2*t) (by simp; omega)
            simp only [Nat.one_mul] at hb
            omega
          · rw [if_neg hdq] at hed
            have hi := graceful_edge_injective ho.1 (e := e-2*t) (d := d-2*t)
              (by simp; omega) (by simp; omega) hed
            omega
  · intro y hy0 hy
    by_cases hylo : y≤2*t
    · obtain ⟨d, hd, hdy⟩ := graceful_edges_coverage ho.1 hy0 (by simpa using hylo)
      simp only [Nat.one_mul] at hd
      refine ⟨2*t+d, by omega, ?_⟩
      rw [path_parent (show 2*t+d<4*t by omega), boundary_difference ht ho (by omega)]
      have hp : ¬2*t+d<2*t-1 := by omega
      have hq : 2*t+d≠2*t-1 := by omega
      have hi : 2*t+d-2*t=d := by omega
      simp only [if_neg hp, if_neg hq, hi]
      exact hdy
    · by_cases hybridge : y=2*t+1
      · refine ⟨2*t-1, by omega, ?_⟩
        rw [path_parent (show 2*t-1<4*t by omega), boundary_difference ht ho (by omega)]
        simp [hybridge]
      · refine ⟨y-2*t-2, by omega, ?_⟩
        rw [path_parent (show y-2*t-2<4*t by omega), boundary_difference ht ho (by omega)]
        have hp : y-2*t-2<2*t-1 := by omega
        rw [if_pos hp]
        omega

end Boundary

theorem even_boundary_zero (t : Nat) (ht : 0<t) : ZeroAt 1 (4*t) (2*t-1) := by
  by_cases he : t=2
  · subst t
    refine ⟨[7,1,8,0,5,2,6,4,3], ?_, ?_⟩ <;> decide
  · obtain ⟨xs, ho⟩ := hasOdd t (t-1) ht (by omega) (by omega)
    refine ⟨labelsFrom (4*t) (boundaryFn t xs), boundary_graceful ht ho, ?_⟩
    rw [labelsFrom_getD _ (by omega)]
    have hi : 2*t-1<2*t := by omega
    have hp : (2*t-1)%2≠0 := by omega
    simp only [boundaryFn, if_pos hi, if_neg hp]
    omega

theorem even_length_zero_half (n v : Nat) (hn : 0<n) (hv : v≤n) :
    ZeroAt 1 (2*n) v := by
  by_cases hcenter : v=n
  · rw [hcenter]
    exact even_center_zero n hn
  · by_cases he : v%2=0
    · obtain ⟨xs, ho, hz, _⟩ := controlled_odd n (v/2) (by omega)
      have hi : 2*(v/2)=v := by omega
      exact ⟨xs, ho.1, by simpa only [hi] using hz⟩
    · by_cases hboundary : v+1=n
      · have ht : 0<n/2 := by omega
        have hlen : 4*(n/2)=2*n := by omega
        have hi : 2*(n/2)-1=v := by omega
        simpa only [hlen, hi] using even_boundary_zero (n/2) ht
      · obtain ⟨xs, ho, _, hm⟩ := controlled_odd n ((v+1)/2) (by omega)
        apply zeroAt_of_zero_or_max ho.1 (by simp; omega)
        right
        have h := hm (by omega)
        have hi : 2*((v+1)/2)-1=v := by omega
        simpa only [hi, Nat.one_mul] using h

theorem path_zero_half (l : Nat) (hl : 0<l) (v : Nat) (hv : 2*v≤l) :
    ZeroAt 1 l v := by
  by_cases he : l%2=0
  · have hlen : 2*(l/2)=l := by omega
    have h := even_length_zero_half (l/2) v (by omega) (by omega)
    simpa only [hlen] using h
  · have hlen : 2*((l+1)/2)-1=l := by omega
    have h := odd_length_zero_half ((l+1)/2) v (by omega) (by omega)
    simpa only [hlen] using h

/-- Every vertex of every nonempty path can receive label zero. -/
theorem path_zero_rotatable (l : Nat) (hl : 0<l) : ZeroRotatable 1 l := by
  intro v hv
  simp only [Nat.one_mul] at hv
  by_cases hhalf : 2*v≤l
  · exact path_zero_half l hl v hhalf
  · apply reverse_zeroAt hv
    exact path_zero_half l hl (l-v) (by omega)

end Spider.Paths
