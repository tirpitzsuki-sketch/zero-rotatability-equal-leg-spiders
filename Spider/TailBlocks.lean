import Spider.OddPaths
import Spider.BalancedOps
import Spider.TailRotation

namespace Spider.Paths

/-- A descending low/high prefix followed by a reversed, complemented odd
alpha path.  This is the even-half block used in the terminal construction. -/
def oddPrefixFn (n c : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i≤2*c then
    if i%2=0 then c-i/2 else 2*n+c+2+i/2
  else 2*n-xs.getD (2*(n+c+1)-1-i) 0+c+1

section OddPrefix
variable {n c v : Nat} {xs : List Nat}
variable (hn : 0<n) (hnv : n=c+v) (ho : Odd n v xs)
local notation "F" => oddPrefixFn n c xs
local notation "U" => n+c+1
include hn hnv ho

theorem oddPrefix_bound {i : Nat} (hi : i<2*U) : F i<2*U := by
  unfold oddPrefixFn
  split
  · split <;> omega
  · have hb := graceful_label_bound ho.1 (v := 2*U-1-i) (by omega)
    omega

theorem oddPrefix_injective {i j : Nat} (hi : i<2*U) (hj : j<2*U)
    (heq : F i=F j) : i=j := by
  by_cases hip : i≤2*c <;> by_cases hjp : j≤2*c
  · simp only [oddPrefixFn,if_pos hip,if_pos hjp] at heq
    split at heq <;> split at heq <;> omega
  · have hb := graceful_label_bound ho.1 (v := 2*U-1-j) (by omega)
    simp only [oddPrefixFn,if_pos hip,if_neg hjp] at heq
    split at heq <;> omega
  · have hb := graceful_label_bound ho.1 (v := 2*U-1-i) (by omega)
    simp only [oddPrefixFn,if_neg hip,if_pos hjp] at heq
    split at heq <;> omega
  · have hb := graceful_label_bound ho.1 (v := 2*U-1-i) (by omega)
    have hb' := graceful_label_bound ho.1 (v := 2*U-1-j) (by omega)
    simp only [oddPrefixFn,if_neg hip,if_neg hjp] at heq
    have hv := graceful_label_injective ho.1 (i := 2*U-1-i) (j := 2*U-1-j)
      (by omega) (by omega) (by omega)
    omega

theorem oddPrefix_surjective {y : Nat} (hy : y<2*U) :
    ∃ i,i<2*U ∧ F i=y := by
  by_cases hlo : y≤c
  · refine ⟨2*(c-y),by omega,?_⟩
    simp only [oddPrefixFn,if_pos (show 2*(c-y)≤2*c by omega),
      Nat.mul_mod_right,if_true]
    omega
  by_cases hhi : 2*n+c+2≤y
  · refine ⟨2*(y-(2*n+c+2))+1,by omega,?_⟩
    simp only [oddPrefixFn,if_pos (show 2*(y-(2*n+c+2))+1≤2*c by omega),
      if_neg (show ¬(2*(y-(2*n+c+2))+1)%2=0 by omega)]
    omega
  · obtain ⟨i,hi,hiy⟩ := graceful_label_coverage ho.1 (x := 2*n+c+1-y) (by omega)
    refine ⟨2*U-1-i,by omega,?_⟩
    simp only [oddPrefixFn,if_neg (show ¬2*U-1-i≤2*c by omega),
      show 2*U-1-(2*U-1-i)=i by omega,hiy]
    omega

theorem oddPrefix_prefix_delta {e : Nat} (he : e<2*c) :
    pathDelta F e=2*n+2+e := by
  unfold pathDelta oddPrefixFn
  rw [if_pos (show e≤2*c by omega),if_pos (show e+1≤2*c by omega)]
  split <;> split <;> unfold adiff <;> omega

theorem oddPrefix_bridge : pathDelta F (2*c)=2*n+1 := by
  have hlast : xs.getD (2*n) 0=n-v := ho.2.2.2
  have h0 : F (2*c)=0 := by simp [oddPrefixFn]
  have h1 : F (2*c+1)=2*n+1 := by
    simp only [oddPrefixFn,if_neg (show ¬2*c+1≤2*c by omega),
      show 2*U-1-(2*c+1)=2*n by omega,hlast]
    omega
  unfold pathDelta
  rw [h0,h1]
  simp [adiff]

theorem oddPrefix_tail_delta {e : Nat} (he₀ : 2*c<e) (he₁ : e<2*U-1) :
    pathDelta F e=edgeDiff (2*n) xs (2*U-2-e) := by
  have hi : 2*U-2-e<2*n := by omega
  have hb := graceful_label_bound ho.1 (v := 2*U-1-e) (by omega)
  have hb' := graceful_label_bound ho.1 (v := 2*U-1-(e+1)) (by omega)
  rw [path_edge xs hi]
  unfold pathDelta oddPrefixFn
  rw [if_neg (show ¬e≤2*c by omega),if_neg (show ¬e+1≤2*c by omega)]
  rw [show 2*n-xs.getD (2*U-1-e) 0+c+1=(2*n-xs.getD (2*U-1-e) 0)+(c+1) by omega,
    show 2*n-xs.getD (2*U-1-(e+1)) 0+c+1=(2*n-xs.getD (2*U-1-(e+1)) 0)+(c+1) by omega]
  rw [adiff_add,adiff_complement (by omega) (by omega),
    show 2*U-1-(e+1)=2*U-2-e by omega,
    show 2*U-2-e+1=2*U-1-e by omega,adiff_comm]

theorem oddPrefix_edges {e : Nat} (he : e<2*U-1) :
    (e<2*c ∧ pathDelta F e=2*n+2+e) ∨
    (e=2*c ∧ pathDelta F e=2*n+1) ∨
    (2*c<e ∧ pathDelta F e=edgeDiff (2*n) xs (2*U-2-e) ∧
      1≤pathDelta F e ∧ pathDelta F e≤2*n) := by
  by_cases hp : e<2*c
  · exact Or.inl ⟨hp,oddPrefix_prefix_delta hn hnv ho hp⟩
  by_cases hb : e=2*c
  · subst e
    exact Or.inr (Or.inl ⟨rfl,oddPrefix_bridge hn hnv ho⟩)
  · have hf := oddPrefix_tail_delta hn hnv ho (by omega : 2*c<e) he
    have hd := graceful_edge_bound ho.1 (e := 2*U-2-e) (by omega)
    exact Or.inr (Or.inr ⟨by omega,hf,by omega,by omega⟩)

theorem oddPrefix_edges_bound {e : Nat} (he : e<2*U-1) :
    1≤pathDelta F e ∧ pathDelta F e<2*U := by
  have h := oddPrefix_edges hn hnv ho he
  omega

theorem oddPrefix_edges_injective {e d : Nat} (he : e<2*U-1) (hd : d<2*U-1)
    (heq : pathDelta F e=pathDelta F d) : e=d := by
  rcases oddPrefix_edges hn hnv ho he with ⟨hep,hef⟩ | ⟨hec,hef⟩ | ⟨het,hef,hel,heu⟩ <;>
    rcases oddPrefix_edges hn hnv ho hd with ⟨hdp,hdf⟩ | ⟨hdc,hdf⟩ | ⟨hdt,hdf,hdl,hdu⟩ <;> try omega
  have h := graceful_edge_injective ho.1 (e := 2*U-2-e) (d := 2*U-2-d)
    (by omega) (by omega) (by omega)
  omega

theorem oddPrefix_edges_surjective {y : Nat} (hy₀ : 1≤y) (hy : y<2*U) :
    ∃ e,e<2*U-1 ∧ pathDelta F e=y := by
  by_cases hbig : 2*n+1<y
  · refine ⟨y-(2*n+2),by omega,?_⟩
    rw [oddPrefix_prefix_delta hn hnv ho (by omega)]
    omega
  by_cases hbridge : y=2*n+1
  · refine ⟨2*c,by omega,?_⟩
    rw [oddPrefix_bridge hn hnv ho,hbridge]
  · obtain ⟨e,he,hey⟩ := graceful_edges_coverage ho.1 (d := y) hy₀ (by omega)
    refine ⟨2*U-2-e,by omega,?_⟩
    rw [oddPrefix_tail_delta hn hnv ho (by omega) (by omega),
      show 2*U-2-(2*U-2-e)=e by omega,hey]

theorem oddPrefix_crosses {e : Nat} (he : e<2*U-1) : Crosses (U-1) (F e) (F (e+1)) := by
  by_cases hp : e<2*c
  · simp only [oddPrefixFn,if_pos (show e≤2*c by omega),
      if_pos (show e+1≤2*c by omega)]
    unfold Crosses
    split <;> split <;> omega
  by_cases hb : e=2*c
  · subst e
    have hlast : xs.getD (2*n) 0=n-v := ho.2.2.2
    simp only [oddPrefixFn,if_pos (show 2*c≤2*c by omega),
      Nat.mul_mod_right,if_true,if_neg (show ¬2*c+1≤2*c by omega),
      show 2*U-1-(2*c+1)=2*n by omega,hlast]
    unfold Crosses
    omega
  · have hc := ho.2.1 (2*U-2-e) (List.mem_range.mpr (by omega))
    have hi : 2*U-2-e<2*n := by omega
    rw [path_parent hi,show 2*U-2-e+1=2*U-1-e by omega] at hc
    have hv := graceful_label_bound ho.1 (v := 2*U-1-e) (by omega)
    have hv' := graceful_label_bound ho.1 (v := 2*U-2-e) (by omega)
    simp only [oddPrefixFn,if_neg (show ¬e≤2*c by omega),
      if_neg (show ¬e+1≤2*c by omega),show 2*U-1-(e+1)=2*U-2-e by omega]
    unfold Crosses at *
    omega

def oddPrefixWitness : BalancedFn U c where
  f := F
  vb := fun _ hi => oddPrefix_bound hn hnv ho hi
  vi := fun _ _ hi hj heq => oddPrefix_injective hn hnv ho hi hj heq
  vs := fun _ hy => oddPrefix_surjective hn hnv ho hy
  eb := fun _ he => oddPrefix_edges_bound hn hnv ho he
  ei := fun _ _ he hd heq => oddPrefix_edges_injective hn hnv ho he hd heq
  es := fun _ hy₀ hy => oddPrefix_edges_surjective hn hnv ho hy₀ hy
  cross := fun _ he => oddPrefix_crosses hn hnv ho he
  first := by simp [oddPrefixFn]
  last := by
    simp only [oddPrefixFn,if_neg (show ¬2*U-1≤2*c by omega),Nat.sub_self,ho.2.2.1]
    omega

theorem oddPrefix_balanced : Balanced U c (oddPrefixWitness hn hnv ho).list :=
  BalancedFn.toBalanced (oddPrefixWitness hn hnv ho) (by omega)

end OddPrefix

def balancedPrefixFn (r s : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i<2*s+2 then
    if i%2=0 then s-i/2 else 2*r+s+1+i/2
  else f (i-(2*s+2))+s+1

theorem balancedPrefix_delta (r s : Nat) (w : BalancedFn r s) (e : Nat) :
    pathDelta (balancedPrefixFn r s w.f) e =
      if e<2*s+1 then 2*r+1+e
      else if e=2*s+1 then 2*r else pathDelta w.f (e-(2*s+2)) := by
  by_cases he : e<2*s+1
  · have h0 : e<2*s+2 := by omega
    have h1 : e+1<2*s+2 := by omega
    simp only [pathDelta, balancedPrefixFn, if_pos h0, if_pos h1, if_pos he]
    unfold adiff
    split <;> split <;> omega
  · by_cases heq : e=2*s+1
    · subst e
      have h0 : 2*s+1<2*s+2 := by omega
      have hp : (2*s+1)%2≠0 := by omega
      have hz : 2*s+1+1-(2*s+2)=0 := by omega
      simp only [pathDelta, balancedPrefixFn, if_pos h0, if_neg hp, hz,
        w.first, Nat.lt_irrefl, if_false, if_true]
      unfold adiff
      omega
    · have h0 : ¬e<2*s+2 := by omega
      have h1 : ¬e+1<2*s+2 := by omega
      have hnext : e+1-(2*s+2)=(e-(2*s+2))+1 := by omega
      simp only [pathDelta, balancedPrefixFn, if_neg h0, if_neg h1, if_neg he,
        if_neg heq, hnext, Nat.add_assoc]
      exact adiff_add _ _ (s+1)

def balancedPrefixWitness (r s : Nat) (hr : s<r) (w : BalancedFn r s) :
    BalancedFn (r+s+1) s where
  f := balancedPrefixFn r s w.f
  vb := by
    intro i hi
    by_cases hp : i<2*s+2
    · simp only [balancedPrefixFn, if_pos hp]
      split <;> omega
    · have hb := w.vb (i-(2*s+2)) (by omega)
      simp only [balancedPrefixFn, if_neg hp]
      omega
  vi := by
    intro i j hi hj heq
    by_cases hip : i<2*s+2
    · by_cases hjp : j<2*s+2
      · simp only [balancedPrefixFn, if_pos hip, if_pos hjp] at heq
        split at heq <;> split at heq <;> omega
      · have hb := w.vb (j-(2*s+2)) (by omega)
        simp only [balancedPrefixFn, if_pos hip, if_neg hjp] at heq
        split at heq <;> omega
    · by_cases hjp : j<2*s+2
      · have hb := w.vb (i-(2*s+2)) (by omega)
        simp only [balancedPrefixFn, if_neg hip, if_pos hjp] at heq
        split at heq <;> omega
      · simp only [balancedPrefixFn, if_neg hip, if_neg hjp] at heq
        have heq' : w.f (i-(2*s+2))=w.f (j-(2*s+2)) := by omega
        have hv := w.vi (i-(2*s+2)) (j-(2*s+2)) (by omega) (by omega) heq'
        omega
  vs := by
    intro y hy
    by_cases hlo : y≤s
    · refine ⟨2*(s-y), by omega, ?_⟩
      have hp : 2*(s-y)<2*s+2 := by omega
      have he : (2*(s-y))%2=0 := by omega
      simp only [balancedPrefixFn, if_pos hp, if_pos he]
      omega
    · by_cases hhi : 2*r+s+1≤y
      · refine ⟨2*(y-(2*r+s+1))+1, by omega, ?_⟩
        have hp : 2*(y-(2*r+s+1))+1<2*s+2 := by omega
        have he : (2*(y-(2*r+s+1))+1)%2≠0 := by omega
        simp only [balancedPrefixFn, if_pos hp, if_neg he]
        omega
      · obtain ⟨i, hi, hiy⟩ := w.vs (y-s-1) (by omega)
        refine ⟨2*s+2+i, by omega, ?_⟩
        have hp : ¬2*s+2+i<2*s+2 := by omega
        have heq : 2*s+2+i-(2*s+2)=i := by omega
        simp only [balancedPrefixFn, if_neg hp, heq, hiy]
        omega
  eb := by
    intro e he
    rw [balancedPrefix_delta]
    by_cases hp : e<2*s+1
    · rw [if_pos hp]
      omega
    · rw [if_neg hp]
      by_cases hq : e=2*s+1
      · rw [if_pos hq]
        omega
      · rw [if_neg hq]
        have hb := w.eb (e-(2*s+2)) (by omega)
        omega
  ei := by
    intro e d he hd hed
    rw [balancedPrefix_delta, balancedPrefix_delta] at hed
    by_cases hep : e<2*s+1
    · by_cases hdp : d<2*s+1
      · simp only [if_pos hep, if_pos hdp] at hed
        omega
      · simp only [if_pos hep, if_neg hdp] at hed
        by_cases hdq : d=2*s+1
        · rw [if_pos hdq] at hed
          omega
        · rw [if_neg hdq] at hed
          have hb := w.eb (d-(2*s+2)) (by omega)
          omega
    · by_cases hdp : d<2*s+1
      · simp only [if_neg hep, if_pos hdp] at hed
        by_cases heq : e=2*s+1
        · rw [if_pos heq] at hed
          omega
        · rw [if_neg heq] at hed
          have hb := w.eb (e-(2*s+2)) (by omega)
          omega
      · simp only [if_neg hep, if_neg hdp] at hed
        by_cases heq : e=2*s+1
        · rw [if_pos heq] at hed
          by_cases hdq : d=2*s+1
          · omega
          · rw [if_neg hdq] at hed
            have hb := w.eb (d-(2*s+2)) (by omega)
            omega
        · rw [if_neg heq] at hed
          by_cases hdq : d=2*s+1
          · rw [if_pos hdq] at hed
            have hb := w.eb (e-(2*s+2)) (by omega)
            omega
          · rw [if_neg hdq] at hed
            have hi := w.ei (e-(2*s+2)) (d-(2*s+2)) (by omega) (by omega) hed
            omega
  es := by
    intro y hy0 hy
    by_cases hylo : y<2*r
    · obtain ⟨e, he, hey⟩ := w.es y hy0 hylo
      refine ⟨2*s+2+e, by omega, ?_⟩
      rw [balancedPrefix_delta]
      have hp : ¬2*s+2+e<2*s+1 := by omega
      have hq : 2*s+2+e≠2*s+1 := by omega
      have heq : 2*s+2+e-(2*s+2)=e := by omega
      simp only [if_neg hp, if_neg hq, heq]
      exact hey
    · by_cases hybridge : y=2*r
      · refine ⟨2*s+1, by omega, ?_⟩
        rw [balancedPrefix_delta]
        simp [hybridge]
      · refine ⟨y-2*r-1, by omega, ?_⟩
        rw [balancedPrefix_delta]
        have hp : y-2*r-1<2*s+1 := by omega
        rw [if_pos hp]
        omega
  cross := by
    intro e he
    by_cases hp : e<2*s+1
    · simp only [balancedPrefixFn,if_pos (show e<2*s+2 by omega),
        if_pos (show e+1<2*s+2 by omega)]
      unfold Crosses
      split <;> split <;> omega
    by_cases hb : e=2*s+1
    · subst e
      simp only [balancedPrefixFn,if_pos (show 2*s+1<2*s+2 by omega),
        if_neg (show ¬(2*s+1)%2=0 by omega),
        if_neg (show ¬2*s+1+1<2*s+2 by omega),
        show 2*s+1+1-(2*s+2)=0 by omega,w.first]
      unfold Crosses
      omega
    · have hc := w.cross (e-(2*s+2)) (by omega)
      simp only [balancedPrefixFn,if_neg (show ¬e<2*s+2 by omega),
        if_neg (show ¬e+1<2*s+2 by omega),show e+1-(2*s+2)=e-(2*s+2)+1 by omega]
      unfold Crosses at *
      omega
  first := by simp [balancedPrefixFn]
  last := by
    have hp : ¬2*(r+s+1)-1<2*s+2 := by omega
    have hi : 2*(r+s+1)-1-(2*s+2)=2*r-1 := by omega
    simp only [balancedPrefixFn, if_neg hp, hi, w.last]
    omega

def reanchorWitness {n a b : Nat} (w : BalancedFn n a) (hab : a=b) : BalancedFn n b where
  f := w.f
  vb := w.vb
  vi := w.vi
  vs := w.vs
  eb := w.eb
  ei := w.ei
  es := w.es
  cross := w.cross
  first := w.first.trans hab
  last := w.last.trans (congrArg (n+·) hab)

/-- Prepend a chosen balanced block; the actual block is retained, so its
special vertex and edge positions remain available to later constructions. -/
def prependWitness {r u a c : Nat} (w : BalancedFn r a) (q : BalancedFn u c)
    (hr : 0<r) (hu : 0<u) (ha : a<r) (hc : c<u) (hanchor : r+c=a+u) :
    BalancedFn (r+u) (a+u) :=
  let wr := reverseWitness w hr ha
  let qr := reanchorWitness (reverseWitness q hu hc) (by omega : u-1-c=r-1-a)
  let z := tailWitness wr qr hr hu (by omega) (by omega)
  reanchorWitness (reverseWitness z (by omega) (by omega)) (by omega)

section PrependChosen
variable {r u a c : Nat} (w : BalancedFn r a) (q : BalancedFn u c)
variable (hr : 0<r) (hu : 0<u) (ha : a<r) (hc : c<u) (hanchor : r+c=a+u)
local notation "PW" => prependWitness w q hr hu ha hc hanchor
include hr hu ha hc hanchor

theorem prependWitness_prefix {i : Nat} (hi : i<2*u) : (PW).f i=q.f i+r := by
  have hb := q.vb i hi
  change reverseComplementFn (r+u)
    (tailFn r u (reverseComplementFn r w.f) (reverseComplementFn u q.f)) i=q.f i+r
  unfold reverseComplementFn tailFn
  rw [if_neg (show ¬2*(r+u)-1-i<2*r by omega)]
  dsimp only
  rw [show 2*u-1-(2*(r+u)-1-i-2*r)=i by omega]
  omega

theorem prependWitness_old {i : Nat} (hi : i<2*r) :
    (PW).f (2*u+i)=raiseHigh r (2*u) (w.f i) := by
  have hb := w.vb i hi
  change reverseComplementFn (r+u)
    (tailFn r u (reverseComplementFn r w.f) (reverseComplementFn u q.f)) (2*u+i)=_
  unfold reverseComplementFn tailFn
  rw [if_pos (show 2*(r+u)-1-(2*u+i)<2*r by omega)]
  dsimp only
  rw [show 2*r-1-(2*(r+u)-1-(2*u+i))=i by omega]
  unfold raiseHigh
  split <;> split <;> omega

theorem prependWitness_prefix_delta {e : Nat} (he : e<2*u-1) :
    pathDelta (PW).f e=pathDelta q.f e := by
  unfold pathDelta
  rw [prependWitness_prefix w q hr hu ha hc hanchor (by omega),
    prependWitness_prefix w q hr hu ha hc hanchor (by omega),adiff_add]

theorem prependWitness_old_delta {e : Nat} (he : e<2*r-1) :
    pathDelta (PW).f (2*u+e)=pathDelta w.f e+2*u := by
  unfold pathDelta
  rw [prependWitness_old w q hr hu ha hc hanchor (by omega),
    show 2*u+e+1=2*u+(e+1) by omega,
    prependWitness_old w q hr hu ha hc hanchor (by omega)]
  exact raiseHigh_difference hr (w.cross e he)

end PrependChosen

end Spider.Paths
