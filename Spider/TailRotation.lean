import Spider.PathReverse
import Spider.AlphaReflection
import Spider.FiniteBijection

namespace Spider.Paths

/-- Reverse the cyclic order after cutting between `i` and `i+1`.
The first vertex is the old vertex `i`, and the last is `i+1`. -/
def cutVertex (n i v : Nat) : Nat := if v≤i then i-v else 2*n+i-v

def cutEdge (n i e : Nat) : Nat :=
  if e<i then i-e-1 else if e=i then i else 2*n+i-e-1

theorem cutVertex_bound {n i v : Nat} (hi : i<2*n-1) (hv : v<2*n) :
    cutVertex n i v<2*n := by
  unfold cutVertex
  split <;> omega

theorem cutVertex_involutive {n i v : Nat} (hi : i<2*n-1) (hv : v<2*n) :
    cutVertex n i (cutVertex n i v)=v := by
  unfold cutVertex
  split <;> split <;> omega

theorem cutVertex_injective {n i v w : Nat} (hi : i<2*n-1)
    (hv : v<2*n) (hw : w<2*n) (heq : cutVertex n i v=cutVertex n i w) : v=w := by
  have h := congrArg (cutVertex n i) heq
  rwa [cutVertex_involutive hi hv,cutVertex_involutive hi hw] at h

theorem cutEdge_bound {n i e : Nat} (hi : i<2*n-1) (he : e<2*n-1) :
    cutEdge n i e<2*n-1 := by
  unfold cutEdge
  split <;> (try split) <;> omega

theorem cutEdge_involutive {n i e : Nat} (hi : i<2*n-1) (he : e<2*n-1) :
    cutEdge n i (cutEdge n i e)=e := by
  unfold cutEdge
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem cutEdge_injective {n i e d : Nat} (hi : i<2*n-1)
    (he : e<2*n-1) (hd : d<2*n-1) (heq : cutEdge n i e=cutEdge n i d) : e=d := by
  have h := congrArg (cutEdge n i) heq
  rwa [cutEdge_involutive hi he,cutEdge_involutive hi hd] at h

def cutFn (n i : Nat) (xs : List Nat) (v : Nat) : Nat := xs.getD (cutVertex n i v) 0

def cutLabels (n i : Nat) (xs : List Nat) : List Nat := labelsFrom (2*n-1) (cutFn n i xs)

section
variable {n a i b : Nat} {xs : List Nat}
variable (ha : a<n) (hi : i<2*n-1) (hB : Balanced n a xs)
variable (hleft : xs.getD i 0=b) (hright : xs.getD (i+1) 0=n+b)
include ha hi hB hleft hright

theorem cutFn_delta {e : Nat} (he : e<2*n-1) :
    adiff (cutFn n i xs e) (cutFn n i xs (e+1)) =
      edgeDiff (2*n-1) xs (cutEdge n i e) := by
  rw [path_edge xs (cutEdge_bound hi he)]
  by_cases hlt : e<i
  · have hv : cutVertex n i e=i-e := by simp [cutVertex]; omega
    have hw : cutVertex n i (e+1)=i-e-1 := by
      simp only [cutVertex,if_pos (show e+1≤i by omega)]
      omega
    have hd : cutEdge n i e=i-e-1 := by simp [cutEdge,hlt]
    unfold cutFn
    rw [hv,hw,hd,show i-e-1+1=i-e by omega,adiff_comm]
  by_cases heq : e=i
  · subst e
    have hfirst : xs.getD 0 0=a := hB.2.2.1
    have hlast : xs.getD (2*n-1) 0=n+a := hB.2.2.2
    have hv : cutVertex n i i=0 := by simp [cutVertex]
    have hw : cutVertex n i (i+1)=2*n-1 := by
      simp only [cutVertex,if_neg (show ¬i+1≤i by omega)]
      omega
    have hd : cutEdge n i i=i := by simp [cutEdge]
    unfold cutFn
    rw [hv,hw,hd,hfirst,hlast,hleft,hright]
    unfold adiff
    omega
  · have hv : cutVertex n i e=2*n+i-e := by simp [cutVertex,show ¬e≤i by omega]
    have hw : cutVertex n i (e+1)=2*n+i-e-1 := by
      simp [cutVertex,show ¬e+1≤i by omega]
      omega
    have hd : cutEdge n i e=2*n+i-e-1 := by simp [cutEdge,hlt,heq]
    unfold cutFn
    rw [hv,hw,hd,show 2*n+i-e-1+1=2*n+i-e by omega,adiff_comm]

theorem cut_graceful : Graceful 1 (2*n-1) (cutLabels n i xs) := by
  unfold cutLabels
  have hf := graceful_of_bijections 1 (2*n-1) (cutFn n i xs)
  simp only [Nat.one_mul] at hf
  apply hf
  · intro v hv
    simpa [cutFn] using graceful_label_bound hB.1 (v := cutVertex n i v)
      (by have := cutVertex_bound hi (by omega : v<2*n); omega)
  · intro v w hv hw heq
    have heq' := graceful_label_injective hB.1
      (i := cutVertex n i v) (j := cutVertex n i w)
      (by have := cutVertex_bound hi (by omega : v<2*n); omega)
      (by have := cutVertex_bound hi (by omega : w<2*n); omega) heq
    exact cutVertex_injective hi (by omega) (by omega) heq'
  · intro y hy
    obtain ⟨v,hv,hvy⟩ := graceful_label_coverage hB.1 (x := y) (by omega)
    refine ⟨cutVertex n i v,by have := cutVertex_bound hi (by omega : v<2*n); omega,?_⟩
    unfold cutFn
    rw [cutVertex_involutive hi (by omega),hvy]
  · intro e he
    rw [path_parent he,cutFn_delta ha hi hB hleft hright he]
    simpa using graceful_edge_bound hB.1 (e := cutEdge n i e)
      (by have := cutEdge_bound hi he; omega)
  · intro e d he hd heq
    rw [path_parent he,path_parent hd,
      cutFn_delta ha hi hB hleft hright he,cutFn_delta ha hi hB hleft hright hd] at heq
    have heq' := graceful_edge_injective hB.1
      (by have := cutEdge_bound hi he; omega) (by have := cutEdge_bound hi hd; omega) heq
    exact cutEdge_injective hi he hd heq'
  · intro y hy₀ hy
    obtain ⟨e,he,hey⟩ := graceful_edges_coverage hB.1 (d := y) hy₀ (by omega)
    have he' : e<2*n-1 := by omega
    have he'' := cutEdge_bound hi he'
    refine ⟨cutEdge n i e,he'',?_⟩
    rw [path_parent he'',cutFn_delta ha hi hB hleft hright he'',cutEdge_involutive hi he',hey]

theorem cut_alpha : Alpha 1 (2*n-1) (n-1) (cutLabels n i xs) := by
  intro e he
  have he' : e<2*n-1 := by have := List.mem_range.mp he; omega
  rw [path_parent he']
  change Crosses (n-1) ((labelsFrom (2*n-1) (cutFn n i xs)).getD e 0)
    ((labelsFrom (2*n-1) (cutFn n i xs)).getD (e+1) 0)
  rw [labelsFrom_getD _ (by omega),labelsFrom_getD _ (by omega)]
  by_cases hlt : e<i
  · have hc := hB.2.1 (i-e-1) (List.mem_range.mpr (by omega))
    rw [path_parent (show i-e-1<2*n-1 by omega),show i-e-1+1=i-e by omega] at hc
    have hv : cutVertex n i e=i-e := by simp [cutVertex]; omega
    have hw : cutVertex n i (e+1)=i-e-1 := by
      simp only [cutVertex,if_pos (show e+1≤i by omega)]
      omega
    unfold cutFn
    rw [hv,hw]
    exact hc.symm
  by_cases heq : e=i
  · subst e
    have hv : cutVertex n i i=0 := by simp [cutVertex]
    have hw : cutVertex n i (i+1)=2*n-1 := by
      simp only [cutVertex,if_neg (show ¬i+1≤i by omega)]
      omega
    unfold cutFn
    rw [hv,hw,hB.2.2.1,hB.2.2.2]
    left
    omega
  · have hc := hB.2.1 (2*n+i-e-1) (List.mem_range.mpr (by omega))
    rw [path_parent (show 2*n+i-e-1<2*n-1 by omega),
      show 2*n+i-e-1+1=2*n+i-e by omega] at hc
    have hv : cutVertex n i e=2*n+i-e := by simp [cutVertex,show ¬e≤i by omega]
    have hw : cutVertex n i (e+1)=2*n+i-e-1 := by
      simp [cutVertex,show ¬e+1≤i by omega]
      omega
    unfold cutFn
    rw [hv,hw]
    exact hc.symm

theorem cut_balanced : Balanced n b (cutLabels n i xs) := by
  refine ⟨cut_graceful ha hi hB hleft hright,cut_alpha ha hi hB hleft hright,?_,?_⟩
  · change (labelsFrom (2*n-1) (cutFn n i xs)).getD 0 0=b
    rw [labelsFrom_getD _ (by omega)]
    simpa [cutFn,cutVertex] using hleft
  · change (labelsFrom (2*n-1) (cutFn n i xs)).getD (2*n-1) 0=n+b
    rw [labelsFrom_getD _ (by omega)]
    have hv : cutVertex n i (2*n-1)=i+1 := by simp [cutVertex,show ¬2*n-1≤i by omega]; omega
    simpa [cutFn,hv] using hright

theorem cut_difference {p : Nat} (hp : p<2*n-1) :
    edgeDiff (2*n-1) (cutLabels n i xs) (cutEdge n i p)=edgeDiff (2*n-1) xs p := by
  have he := cutEdge_bound hi hp
  rw [path_edge _ he]
  change adiff ((labelsFrom (2*n-1) (cutFn n i xs)).getD (cutEdge n i p) 0)
    ((labelsFrom (2*n-1) (cutFn n i xs)).getD (cutEdge n i p+1) 0)=_
  rw [labelsFrom_getD _ (by omega),labelsFrom_getD _ (by omega),
    cutFn_delta ha hi hB hleft hright he,cutEdge_involutive hi hp]

end

theorem balanced_reflect {n a : Nat} {xs : List Nat} (ha : a<n)
    (hB : Balanced n a xs) :
    Balanced n (n-1-a) (reflectLabels (n-1) (2*n-1) xs) := by
  have hg := reflect_graceful (by omega : n-1≤1*(2*n-1)) hB.1 hB.2.1
  have hα := reflect_alpha hB.1 hB.2.1
  have hlen : xs.length=2*n := by have := graceful_length hB.1; omega
  simp only [Nat.one_mul] at hg hα
  refine ⟨hg,hα,?_,?_⟩
  · unfold reflectLabels
    rw [getD_map_valid _ (by omega) 0 0,hB.2.2.1]
    simp [alphaReflect,show a≤n-1 by omega]
  · unfold reflectLabels
    rw [getD_map_valid _ (by omega) 0 0,hB.2.2.2]
    simp only [alphaReflect,if_neg (show ¬n+a≤n-1 by omega)]
    omega

/-- A minimum edge survives a genuine cycle cut and becomes a maximum edge
after reversing the two alpha label classes. -/
theorem cut_minimum_to_maximum {n a i b p : Nat} {xs : List Nat}
    (ha : a<n) (hi : i<2*n-1) (hB : Balanced n a xs)
    (hleft : xs.getD i 0=b) (hright : xs.getD (i+1) 0=n+b)
    (hp : p<2*n-1) (hmin : edgeDiff (2*n-1) xs p=1) :
    ∃ ys, Balanced n (n-1-b) ys ∧
      edgeDiff (2*n-1) ys (cutEdge n i p)=2*n-1 := by
  have hb : b<n := by
    have hbound := graceful_label_bound hB.1 (v := i+1) (by omega)
    rw [hright] at hbound
    omega
  have hrot := cut_balanced ha hi hB hleft hright
  refine ⟨reflectLabels (n-1) (2*n-1) (cutLabels n i xs),balanced_reflect hb hrot,?_⟩
  have hdelta := edgeDiff_reflect hrot.1 hrot.2.1
    (e := cutEdge n i p) (by have := cutEdge_bound hi hp; omega)
  simp only [Nat.one_mul] at hdelta
  rw [hdelta,cut_difference ha hi hB hleft hright hp,hmin]
  omega

end Spider.Paths
