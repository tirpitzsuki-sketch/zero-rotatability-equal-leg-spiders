import Spider.TailBlocks
import Spider.OddMinimumTail
import Spider.Transfer

namespace Spider.Paths

theorem BalancedFn.list_getD {n a i : Nat} (w : BalancedFn n a) (hi : i<2*n) :
    w.list.getD i 0=w.f i := by
  exact labelsFrom_getD w.f (by omega)

theorem balancedFn_cut_minimum {n a i b p : Nat} (w : BalancedFn n a)
    (ha : a<n) (hi : i<2*n-1)
    (hleft : w.f i=b) (hright : w.f (i+1)=n+b)
    (hp : p<2*n-1) (hmin : pathDelta w.f p=1) :
    HasBalancedMaximum n (n-1-b) (cutEdge n i p) := by
  have hB := w.toBalanced (by omega)
  have hl : w.list.getD i 0=b := (w.list_getD (by omega)).trans hleft
  have hr : w.list.getD (i+1) 0=n+b := (w.list_getD (by omega)).trans hright
  have hd : edgeDiff (2*n-1) w.list p=1 := (w.list_delta hp).trans hmin
  obtain ⟨ys,hb,hm⟩ := cut_minimum_to_maximum ha hi hB hl hr hp hd
  exact ⟨ys,hb,cutEdge_bound hi hp,hm⟩

theorem odd_tail_balanced (c v offset : Nat) (hv : 2≤v) (ho : offset<4)
    (hcv : v+5≤c) :
    HasBalancedMaximum (4*c+2*v+3) (2*c+v+1)
      (2*(4*c+2*v+3)-(2*v+offset)-2) := by
  let n := c+v+1
  let u := n+c+1
  let r := 2*c+v+1
  have hn : n=c+v+1 := rfl
  have hu : u=2*c+v+2 := by dsimp [u,n]; omega
  have hr : r=2*c+v+1 := rfl
  obtain ⟨bs,hb,hj,hmin⟩ := minimum_tail n v offset hv ho (by omega)
  let w := BalancedFn.ofBalanced (by omega : 0<n) hb
  let q := reanchorWitness (reverseWitness w (by omega) (by omega)) (by omega : n-1-v=c)
  let block := balancedPrefixWitness n c (by omega) q
  obtain ⟨base⟩ := hasBalancedFn r (c-1) (by omega) (by omega)
  let total := prependWitness base block (by omega) (by omega) (by omega) (by omega) (by omega)
  have hleft : total.f (2*c)=r := by
    change (prependWitness base block _ _ _ _ _).f (2*c)=r
    rw [prependWitness_prefix base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change balancedPrefixFn n c q.f (2*c)+r=r
    simp [balancedPrefixFn]
  have hright : total.f (2*c+1)=(r+u)+r := by
    change (prependWitness base block _ _ _ _ _).f (2*c+1)=(r+u)+r
    rw [prependWitness_prefix base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change balancedPrefixFn n c q.f (2*c+1)+r=(r+u)+r
    simp only [balancedPrefixFn,if_pos (show 2*c+1<2*c+2 by omega),
      if_neg (show ¬(2*c+1)%2=0 by omega)]
    omega
  have hminimum : pathDelta total.f (2*c+(2*v+offset)+1)=1 := by
    change pathDelta (prependWitness base block _ _ _ _ _).f (2*c+(2*v+offset)+1)=1
    rw [prependWitness_prefix_delta base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change pathDelta (balancedPrefixFn n c q.f) (2*c+(2*v+offset)+1)=1
    rw [balancedPrefix_delta]
    simp only [if_neg (show ¬2*c+(2*v+offset)+1<2*c+1 by omega),
      if_neg (show ¬2*c+(2*v+offset)+1=2*c+1 by omega)]
    change pathDelta (reverseComplementFn n w.f) (2*c+(2*v+offset)+1-(2*c+2))=1
    rw [show 2*c+(2*v+offset)+1-(2*c+2)=2*v+offset-1 by omega,
      reverseComplementFn_delta w (by omega) (by omega),
      show 2*n-2-(2*v+offset-1)=2*n-1-(2*v+offset) by omega]
    simpa only [path_edge bs hj,pathDelta,BalancedFn.ofBalanced,w] using hmin
  have hresult := balancedFn_cut_minimum total (by omega) (by omega)
    hleft hright (p := 2*c+(2*v+offset)+1) (by omega) hminimum
  change HasBalancedMaximum (r+u) (r+u-1-r)
    (cutEdge (r+u) (2*c) (2*c+(2*v+offset)+1)) at hresult
  have hsize : r+u=4*c+2*v+3 := by omega
  have hanchor : r+u-1-r=2*c+v+1 := by omega
  have hindex : cutEdge (r+u) (2*c) (2*c+(2*v+offset)+1)=
      2*(4*c+2*v+3)-(2*v+offset)-2 := by
    unfold cutEdge
    split <;> (try split) <;> omega
  rw [hanchor,hindex] at hresult
  rw [hsize] at hresult
  exact hresult

theorem even_tail_balanced (c v offset : Nat) (hv : 2≤v) (ho : offset<4)
    (hcv : 2*v+6≤c) :
    HasBalancedMaximum (4*c+2*v) (2*c+v-1)
      (2*(4*c+2*v)-(2*v+offset)-3) := by
  let n := c+v
  let u := n+c+1
  let r := 2*c+v-1
  have hn : n=c+v := rfl
  have hu : u=2*c+v+1 := by dsimp [u,n]; omega
  have hr : r=2*c+v-1 := rfl
  obtain ⟨os,hodd,hj,hmin⟩ := odd_minimum_tail n v offset hv ho (by omega)
  let block := oddPrefixWitness (by omega : 0<n) hn hodd
  obtain ⟨base⟩ := hasBalancedFn r (c-2) (by omega) (by omega)
  let total := prependWitness base block (by omega) (by omega) (by omega) (by omega) (by omega)
  have hleft : total.f (2*c-2)=r+1 := by
    change (prependWitness base block _ _ _ _ _).f (2*c-2)=r+1
    rw [prependWitness_prefix base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change oddPrefixFn n c os (2*c-2)+r=r+1
    simp only [oddPrefixFn,if_pos (show 2*c-2≤2*c by omega),
      if_pos (show (2*c-2)%2=0 by omega)]
    omega
  have hright : total.f (2*c-2+1)=(r+u)+(r+1) := by
    change (prependWitness base block _ _ _ _ _).f (2*c-2+1)=(r+u)+(r+1)
    rw [prependWitness_prefix base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change oddPrefixFn n c os (2*c-2+1)+r=(r+u)+(r+1)
    simp only [oddPrefixFn,if_pos (show 2*c-2+1≤2*c by omega),
      if_neg (show ¬(2*c-2+1)%2=0 by omega)]
    omega
  have hminimum : pathDelta total.f (2*c+(2*v+offset))=1 := by
    change pathDelta (prependWitness base block _ _ _ _ _).f (2*c+(2*v+offset))=1
    rw [prependWitness_prefix_delta base block (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    change pathDelta (oddPrefixFn n c os) (2*c+(2*v+offset))=1
    rw [oddPrefix_tail_delta (by omega) hn hodd (by omega) (by omega)]
    have hindex : 2*(n+c+1)-2-(2*c+(2*v+offset))=2*n-(2*v+offset) := by omega
    rw [hindex,hmin]
  have hresult := balancedFn_cut_minimum total (by omega) (by omega)
    hleft hright (p := 2*c+(2*v+offset)) (by omega) hminimum
  change HasBalancedMaximum (r+u) (r+u-1-(r+1))
    (cutEdge (r+u) (2*c-2) (2*c+(2*v+offset))) at hresult
  have hsize : r+u=4*c+2*v := by omega
  have hanchor : r+u-1-(r+1)=2*c+v-1 := by omega
  have hindex : cutEdge (r+u) (2*c-2) (2*c+(2*v+offset))=
      2*(4*c+2*v)-(2*v+offset)-3 := by
    unfold cutEdge
    split <;> (try split) <;> omega
  rw [hanchor,hindex] at hresult
  rw [hsize] at hresult
  exact hresult

end Spider.Paths
