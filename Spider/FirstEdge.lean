import Spider.Attach
import Spider.PathDefs

set_option maxHeartbeats 1500000

namespace Spider.FirstEdge

def label (m v : Nat) : Nat :=
  if v=0 then 2*m+2
  else if v≤2*m+1 then
    if (v-1)%2=0 then (v-1)/2 else 4*m+2-(v-1)/2
  else if v=4*m+2 then m+1
  else if (v-(2*m+2))%2=0 then 2*m+1-(v-(2*m+2))/2
  else 2*m+3+(v-(2*m+2))/2

def difference (m e : Nat) : Nat :=
  if e=0 then 2*m+2 else if e≤2*m then 4*m+3-e else e-2*m

theorem label_bound {m v : Nat} (hv : v≤4*m+2) : label m v≤4*m+2 := by
  unfold label
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem label_injective {m v w : Nat} (hm : 0<m) (hv : v≤4*m+2) (hw : w≤4*m+2)
    (heq : label m v=label m w) : v=w := by
  unfold label at heq
  split at heq <;> (try split at heq) <;> (try split at heq) <;>
    (try split at heq) <;> (try split at heq) <;> (try split at heq) <;>
    (try split at heq) <;> (try split at heq) <;> (try split at heq) <;> omega

theorem label_surjective {m y : Nat} (hm : 0<m) (hy : y≤4*m+2) :
    ∃ v,v≤4*m+2 ∧ label m v=y := by
  by_cases hlo : y≤m
  · refine ⟨2*y+1,by omega,?_⟩
    simp only [label,if_neg (show ¬2*y+1=0 by omega),
      if_pos (show 2*y+1≤2*m+1 by omega),show 2*y+1-1=2*y by omega,
      Nat.mul_mod_right,if_true]
    omega
  by_cases hlast : y=m+1
  · exact ⟨4*m+2,by omega,by simp [label,show ¬4*m+2≤2*m+1 by omega,hlast]⟩
  by_cases hcenter : y=2*m+2
  · exact ⟨0,by omega,by simp [label,hcenter]⟩
  by_cases hhi : 3*m+3≤y
  · refine ⟨2*(4*m+2-y)+2,by omega,?_⟩
    simp only [label,if_neg (show ¬2*(4*m+2-y)+2=0 by omega),
      if_pos (show 2*(4*m+2-y)+2≤2*m+1 by omega),
      if_neg (show ¬(2*(4*m+2-y)+2-1)%2=0 by omega)]
    omega
  by_cases hmidlow : y≤2*m+1
  · refine ⟨2*m+2+2*(2*m+1-y),by omega,?_⟩
    simp only [label,if_neg (show ¬2*m+2+2*(2*m+1-y)=0 by omega),
      if_neg (show ¬2*m+2+2*(2*m+1-y)≤2*m+1 by omega),
      if_neg (show ¬2*m+2+2*(2*m+1-y)=4*m+2 by omega),Nat.add_sub_cancel_left,
      Nat.mul_mod_right,if_true]
    omega
  · refine ⟨2*m+2+2*(y-(2*m+3))+1,by omega,?_⟩
    simp only [label,if_neg (show ¬2*m+2+2*(y-(2*m+3))+1=0 by omega),
      if_neg (show ¬2*m+2+2*(y-(2*m+3))+1≤2*m+1 by omega),
      if_neg (show ¬2*m+2+2*(y-(2*m+3))+1=4*m+2 by omega),
      if_neg (show ¬(2*m+2+2*(y-(2*m+3))+1-(2*m+2))%2=0 by omega)]
    omega

theorem difference_formula {m e : Nat} (hm : 0<m) (he : e<4*m+2) :
    adiff (label m (parent (2*m+1) e)) (label m (e+1))=difference m e := by
  by_cases hfirst : e<2*m+1
  · rw [Paths.path_parent hfirst]
    unfold label difference adiff
    (repeat' split) <;> omega
  · have hmod : e%(2*m+1)=e-(2*m+1) := by
      have h := block_mod (a := 1) (r := e-(2*m+1)) (l := 2*m+1) (by omega)
      simp only [Nat.one_mul] at h
      rw [show (2*m+1)+(e-(2*m+1))=e by omega] at h
      exact h
    simp only [parent,hmod]
    unfold label difference adiff
    (repeat' split) <;> omega

theorem difference_bound {m e : Nat} (he : e<4*m+2) :
    1≤difference m e ∧ difference m e≤4*m+2 := by
  unfold difference
  split <;> (try split) <;> omega

theorem difference_injective {m e d : Nat} (he : e<4*m+2) (hd : d<4*m+2)
    (heq : difference m e=difference m d) : e=d := by
  unfold difference at heq
  split at heq <;> (try split at heq) <;> (try split at heq) <;> (try split at heq) <;> omega

theorem difference_surjective {m y : Nat} (hy₀ : 1≤y) (hy : y≤4*m+2) :
    ∃ e,e<4*m+2 ∧ difference m e=y := by
  by_cases hcenter : y=2*m+2
  · exact ⟨0,by omega,by simp [difference,hcenter]⟩
  by_cases hlo : y≤2*m+1
  · refine ⟨y+2*m,by omega,?_⟩
    simp only [difference,if_neg (show ¬y+2*m=0 by omega),
      if_neg (show ¬y+2*m≤2*m by omega)]
    omega
  · refine ⟨4*m+3-y,by omega,?_⟩
    simp only [difference,if_neg (show ¬4*m+3-y=0 by omega),
      if_pos (show 4*m+3-y≤2*m by omega)]
    omega

def labels (m : Nat) := labelsFrom (4*m+2) (label m)

theorem graceful (m : Nat) (hm : 0<m) : Graceful 2 (2*m+1) (labels m) := by
  have hq : 2*(2*m+1)=4*m+2 := by omega
  unfold labels
  rw [←hq]
  apply graceful_of_bijections
  · intro v hv
    have hb := label_bound (m := m) (v := v) (by omega)
    omega
  · intro v w hv hw heq
    exact label_injective hm (by omega) (by omega) heq
  · intro y hy
    obtain ⟨v,hv,hvy⟩ := label_surjective hm (by omega : y≤4*m+2)
    exact ⟨v,by omega,hvy⟩
  · intro e he
    rw [difference_formula hm (by omega)]
    have h := difference_bound (e := e) (m := m) (by omega)
    omega
  · intro e d he hd heq
    rw [difference_formula hm (by omega),difference_formula hm (by omega)] at heq
    exact difference_injective (by omega) (by omega) heq
  · intro y hy₀ hy
    obtain ⟨e,he,hey⟩ := difference_surjective hy₀ (by omega : y≤4*m+2)
    exact ⟨e,by omega,(difference_formula hm he).trans hey⟩

theorem alpha (m : Nat) (hm : 0<m) : Alpha 2 (2*m+1) (2*m+1) (labels m) := by
  intro e he
  have he' : e<4*m+2 := by have := List.mem_range.mp he; omega
  have hp := parent_le (2*m+1) e
  change Crosses (2*m+1) ((labelsFrom (4*m+2) (label m)).getD (parent (2*m+1) e) 0)
    ((labelsFrom (4*m+2) (label m)).getD (e+1) 0)
  rw [labelsFrom_getD _ (by omega),labelsFrom_getD _ (by omega)]
  by_cases hfirst : e<2*m+1
  · rw [Paths.path_parent hfirst]
    unfold label Crosses
    (repeat' split) <;> omega
  · have hmod : e%(2*m+1)=e-(2*m+1) := by
      have h := block_mod (a := 1) (r := e-(2*m+1)) (l := 2*m+1) (by omega)
      simp only [Nat.one_mul] at h
      rw [show (2*m+1)+(e-(2*m+1))=e by omega] at h
      exact h
    simp only [parent,hmod]
    unfold label Crosses
    (repeat' split) <;> omega

theorem maximum (k m : Nat) (hk : 2≤k) (hm : 0<m) : MaximumAt k (2*m+1) 1 := by
  apply alpha_seed_to_any_legs hk (by omega) (graceful m hm) (alpha m hm)
  · right
    change (labelsFrom (4*m+2) (label m)).getD 0 0=2*m+1+1
    rw [labelsFrom_getD _ (by omega)]
    simp [label]
  · omega
  · unfold edgeDiff labels
    rw [labelsFrom_getD _ (by have := parent_le (2*m+1) 1; omega),
      labelsFrom_getD _ (by omega),difference_formula hm (by omega)]
    simp [difference,show 1≤2*m by omega]
    omega

end Spider.FirstEdge
