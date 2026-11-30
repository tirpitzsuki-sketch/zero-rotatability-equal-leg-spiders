import Spider.MinimumTail
import Spider.OddPaths

namespace Spider.Paths

theorem odd_minimum_tail (n v offset : Nat) (hv : 2≤v) (ho : offset<4)
    (hn : 3*v+6≤n) :
    ∃ xs, Odd n v xs ∧ 2*n-(2*v+offset)<2*n ∧
      edgeDiff (2*n) xs (2*n-(2*v+offset))=1 := by
  let t := n-v
  have ht : 2*v+6≤t := by dsimp [t]; omega
  have hnt : n=v+t := by dsimp [t]; omega
  obtain ⟨bs,hb,hj,hmin⟩ := minimum_tail t v offset hv ho ht
  let w := BalancedFn.ofBalanced (by omega : 0<t) hb
  let rw := reverseWitness w (by omega) (by omega)
  have hb' : Balanced t (t-v-1) rw.list := by
    have h := rw.toBalanced (by omega)
    have ha : t-1-v=t-v-1 := by omega
    simpa only [rw,ha] using h
  have hu : v+1≤t := by omega
  let f := oddFn v t rw.list
  have hodd := odd_of_balanced hu hb'
  have hodd' : Odd n v (labelsFrom (2*n) f) := by
    simpa only [←hnt,f] using hodd
  refine ⟨labelsFrom (2*n) f,hodd',by omega,?_⟩
  have he : 2*n-(2*v+offset)<2*n := by omega
  rw [path_edge _ he,labelsFrom_getD _ (by omega),labelsFrom_getD _ (by omega)]
  change adiff (oddFn v t rw.list (2*n-(2*v+offset)))
    (oddFn v t rw.list (2*n-(2*v+offset)+1))=1
  rw [oddFn_tail_difference hu (by omega) (by omega)]
  have hi : 2*(v+t)-(2*n-(2*v+offset))-1=2*v+offset-1 := by omega
  rw [hi,rw.list_delta (by omega)]
  change pathDelta (reverseComplementFn t w.f) (2*v+offset-1)=1
  rw [reverseComplementFn_delta w (by omega) (by omega)]
  have hi' : 2*t-2-(2*v+offset-1)=2*t-1-(2*v+offset) := by omega
  rw [hi']
  simpa only [path_edge bs hj,pathDelta,BalancedFn.ofBalanced,w] using hmin

end Spider.Paths
