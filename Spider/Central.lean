import Spider.Grid
import Spider.CentralArithmetic

namespace Spider.Central

open CentralArithmetic

def vertexGrid (k l : Nat) (p : Nat × Nat) : Nat × Nat :=
  (if p.2 % 2 = 0 then k-1-p.1 else p.1, depthPerm l p.2)

def vertexInverse (k l : Nat) (p : Nat × Nat) : Nat × Nat :=
  let r := depthUnperm l p.2
  (if r % 2 = 0 then k-1-p.1 else p.1, r)

theorem vertex_bijection (k l : Nat) :
    GridBijection k l (vertexGrid k l) (vertexInverse k l) := by
  constructor
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    constructor
    · dsimp [vertexGrid]
      split <;> omega
    · exact depthPerm_bound l p.2 hp.2
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    constructor
    · dsimp [vertexInverse]
      split <;> omega
    · exact depthUnperm_bound l p.2 hp.2
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    apply Prod.ext
    · change (if depthUnperm l (depthPerm l p.2) % 2 = 0 then
        k-1-(if p.2 % 2 = 0 then k-1-p.1 else p.1)
        else (if p.2 % 2 = 0 then k-1-p.1 else p.1)) = p.1
      rw [depthUnperm_depthPerm l p.2 hp.2]
      split <;> omega
    · exact depthUnperm_depthPerm l p.2 hp.2
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    apply Prod.ext
    · dsimp [vertexGrid, vertexInverse]
      split <;> omega
    · exact depthPerm_depthUnperm l p.2 hp.2

def edgeGrid (k l : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.2 = 0 then (k-1-p.1,l-1)
  else (armFold k p.1, if 2*p.1 < k then l-1-p.2 else p.2-1)

def edgeInverse (k l : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.2+1 = l then (k-1-p.1,0)
  else let a := armUnfold k p.1
       (a, if 2*a < k then l-1-p.2 else p.2+1)

theorem edge_bijection (k l : Nat) :
    GridBijection k l (edgeGrid k l) (edgeInverse k l) := by
  constructor
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    dsimp [edgeGrid]
    split
    · constructor <;> omega
    · constructor
      · exact armFold_bound k p.1 hp.1
      · dsimp
        split <;> omega
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    dsimp [edgeInverse]
    split
    · constructor <;> omega
    · constructor
      · exact armUnfold_bound k p.1 hp.1
      · dsimp
        split <;> omega
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    by_cases hz : p.2=0
    · have hl : l-1+1=l := by omega
      apply Prod.ext
      · simp [edgeGrid, edgeInverse, hz, hl]
        omega
      · simp [edgeGrid, edgeInverse, hz, hl]
    · by_cases hlow : 2*p.1 < k
      · have hn : l-1-p.2+1 ≠ l := by omega
        simp only [edgeGrid, if_neg hz, if_pos hlow, edgeInverse, hn, if_false,
          armUnfold_armFold k p.1 hp.1, if_pos hlow]
        apply Prod.ext
        · rfl
        · dsimp <;> omega
      · have hn : p.2-1+1 ≠ l := by omega
        simp only [edgeGrid, if_neg hz, if_neg hlow, edgeInverse, hn, if_false,
          armUnfold_armFold k p.1 hp.1, if_neg hlow]
        apply Prod.ext
        · rfl
        · dsimp <;> omega
  · intro p hp
    have ha := hp.1
    have hr := hp.2
    by_cases hz : p.2+1=l
    · simp only [edgeInverse, if_pos hz, edgeGrid, if_true]
      apply Prod.ext <;> dsimp <;> omega
    · have ha := armUnfold_bound k p.1 hp.1
      by_cases hlow : 2 * armUnfold k p.1 < k
      · have hn : l-1-p.2 ≠ 0 := by omega
        simp only [edgeInverse, if_neg hz, if_pos hlow, edgeGrid, if_neg hn,
          armFold_armUnfold k p.1 hp.1, if_pos hlow]
        apply Prod.ext
        · rfl
        · dsimp <;> omega
      · have hn : p.2+1 ≠ 0 := by omega
        simp only [edgeInverse, if_neg hz, if_neg hlow, edgeGrid, if_neg hn,
          armFold_armUnfold k p.1 hp.1, if_neg hlow]
        apply Prod.ext
        · rfl
        · dsimp <;> omega

def label (k l : Nat) : Nat → Nat := rootGridLabel l (vertexGrid k l)

@[simp] theorem label_zero (k l : Nat) : label k l 0 = 0 := by simp [label]

theorem label_block {k l a r : Nat} (hl : 0 < l) (hr : r < l) :
    label k l (a*l+r+1) =
      (if r%2=0 then (k-1-a)*l+(l-1-r/2)+1 else a*l+r/2+1) := by
  rw [label, rootGridLabel_block hl hr]
  dsimp [vertexGrid, depthPerm]
  split <;> simp_all

theorem label_block_simple {k l a r : Nat} (hl : 0 < l) (hr : r < l) :
    label k l (a*l+r+1) =
      (if r%2=0 then (k-1-a)*l+l-r/2 else a*l+r/2+1) := by
  rw [label_block hl hr]
  split <;> omega

theorem numeric_edge {k l a r : Nat} (ha : a < k) (hr0 : 0 < r) (hr : r < l) :
    adiff ((k-1-a)*l+l) (a*l+r) =
      armFold k a*l+(if 2*a < k then l-1-r else r-1)+1 := by
  have hbase := Nat.mul_le_mul_right l (show a+1 ≤ k by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hbase
  by_cases hlow : 2*a < k
  · have hh := Nat.mul_le_mul_right l (show 2*a+1 ≤ k by omega)
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hh
    simp only [armFold, if_pos hlow, adiff, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  · have hh := Nat.mul_le_mul_right l (show k ≤ 2*a by omega)
    simp only [Nat.mul_assoc] at hh
    simp only [armFold, if_neg hlow, adiff, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    omega

theorem difference_block {k l a r : Nat} (hl : 0 < l) (ha : a < k) (hr : r < l) :
    adiff (label k l (parent l (a*l+r))) (label k l (a*l+r+1)) =
      (edgeGrid k l (a,r)).1*l+(edgeGrid k l (a,r)).2+1 := by
  have hp : parent l (a*l+r) = if r=0 then 0 else a*l+r := by
    simp [parent, block_mod hr]
  rw [hp, label_block_simple hl hr]
  by_cases hz : r=0
  · subst r
    simp only [if_true, label_zero, Nat.zero_mod, Nat.zero_div, Nat.sub_zero,
      edgeGrid, adiff, Nat.zero_sub, Nat.add_zero]
    omega
  · have hpred : a*l+r = a*l+(r-1)+1 := by omega
    rw [if_neg hz, hpred, label_block_simple hl (show r-1<l by omega)]
    have hdiff :
        adiff (if (r-1)%2=0 then (k-1-a)*l+l-(r-1)/2 else a*l+(r-1)/2+1)
          (if r%2=0 then (k-1-a)*l+l-r/2 else a*l+r/2+1) =
        adiff ((k-1-a)*l+l) (a*l+r) := by
      unfold adiff
      split <;> split <;> omega
    rw [hdiff, numeric_edge ha (by omega) hr]
    simp only [edgeGrid, if_neg hz]

theorem difference_formula {k l : Nat} (hl : 0 < l) {e : Nat} (he : e < k*l) :
    adiff (label k l (parent l e)) (label k l (e+1)) =
      flattenGrid l (edgeGrid k l) e+1 := by
  have ha : e/l < k := (Nat.div_lt_iff_lt_mul hl).mpr he
  have hr : e%l < l := Nat.mod_lt e hl
  have h := difference_block hl ha hr
  rw [block_reconstruct] at h
  exact h

def labels (k l : Nat) : List Nat := labelsFrom (k*l) (label k l)

theorem central_graceful (k l : Nat) (hl : 0 < l) : Graceful k l (labels k l) := by
  apply graceful_from_grids hl (vertex_bijection k l) (edge_bijection k l)
  intro e he
  exact difference_formula hl he

theorem central_zero (k l : Nat) : (labels k l).getD 0 0 = 0 := by
  rw [labels, labelsFrom_getD _ (Nat.zero_le _), label_zero]

theorem center_zeroAt (k l : Nat) (hl : 0 < l) : ZeroAt k l 0 :=
  ⟨labels k l, central_graceful k l hl, central_zero k l⟩

theorem central_first_maximum (k l : Nat) (hk : 0 < k) (hl : 0 < l) :
    edgeDiff l (labels k l) 0 = k*l := by
  have hq : 0 < k*l := Nat.mul_pos hk hl
  unfold edgeDiff
  rw [parent_zero, central_zero]
  rw [labels, labelsFrom_getD _ (by omega)]
  have h := label_block_simple (k := k) (a := 0) (r := 0) hl hl
  simp only [Nat.zero_mul, Nat.zero_add, Nat.zero_mod, Nat.zero_div,
    Nat.sub_zero, if_true] at h
  rw [h]
  have heq : (k-1)*l+l = k*l := by
    have hk' : k-1+1=k := by omega
    have ht := congrArg (fun x => x*l) hk'
    simpa [Nat.add_mul] using ht
  simp [adiff, heq]

theorem central_maximumAt (k l : Nat) (hk : 0 < k) (hl : 0 < l) : MaximumAt k l 0 :=
  ⟨labels k l, central_graceful k l hl, central_first_maximum k l hk hl⟩

end Spider.Central
