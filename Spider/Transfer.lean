import Spider.Attach
import Spider.HoleSemantics

namespace Spider.Transfer

open Paths

def liftB (m x : Nat) : Nat := if x<m then x else x+2*m+3

theorem liftB_injective (m x y : Nat) (heq : liftB m x = liftB m y) : x=y := by
  unfold liftB at heq
  split at heq <;> split at heq <;> omega

theorem liftB_shape {m x : Nat} (hx : x < 2*m) :
    liftB m x ≤ 4*m+2 ∧ (liftB m x < m ∨ 3*m+3 ≤ liftB m x) := by
  unfold liftB
  split <;> omega

theorem liftB_surjective {m y : Nat} (hy : y ≤ 4*m+2)
    (hout : y<m ∨ 3*m+3≤y) : ∃ x, x < 2*m ∧ liftB m x=y := by
  rcases hout with hlo | hhi
  · exact ⟨y, by omega, by simp [liftB, hlo]⟩
  · refine ⟨y-(2*m+3), by omega, ?_⟩
    have hn : ¬y-(2*m+3)<m := by omega
    simp only [liftB, if_neg hn]
    omega

theorem liftB_shift (m x : Nat) (hm : 0<m) :
    liftB m x = Extension.shift (m-1) (2*m+3) x := by
  unfold liftB Extension.shift
  split <;> split <;> omega

theorem liftB_difference {m x y : Nat} (hm : 0<m)
    (hc : Crosses (m-1) x y) :
    adiff (liftB m x) (liftB m y) = adiff x y + (2*m+3) := by
  rw [liftB_shift m x hm, liftB_shift m y hm]
  exact Extension.shift_cross_difference hc

theorem liftB_crosses {m x y : Nat} (hm : 0<m)
    (hc : Crosses (m-1) x y) : Crosses (2*m) (liftB m x) (liftB m y) := by
  unfold liftB Crosses at *
  split <;> split <;> omega

def assemble (m a : Nat) (B P : List Nat) (v : Nat) : Nat :=
  if v=0 then 2*m
  else if v=1 then 2*m+a+3
  else if v≤2*m+1 then liftB m (B.getD (v-2) 0)
  else P.getD (v-(2*m+1)) 0 + m

section
variable {m a : Nat} {B P : List Nat}
variable (ha : a<m) (hB : Balanced m a B) (hP : Hole m (a+3) P)

include hB in
private theorem b_bound {i : Nat} (hi : i < 2*m) : B.getD i 0 < 2*m := by
  have := graceful_label_bound hB.1 (v := i) (by omega)
  omega

include ha hP in
private theorem p_bound {i : Nat} (hi : i ≤ 2*m+1) :
    P.getD i 0 ≤ 2*m+2 ∧ P.getD i 0 ≠ m+(a+3) :=
  hole_label_bound hP (by omega) hi

include ha hP in
private theorem p_noncentral {i : Nat} (hi0 : 0<i) (hi : i ≤ 2*m+1) :
    P.getD i 0 ≠ m := by
  intro heq
  have hz : P.getD 0 0 = m := hP.2.2.2.1
  have hi' := hole_label_injective hP (by omega) hi (by omega) (heq.trans hz.symm)
  omega

include ha hB hP

theorem assemble_cases {v : Nat} (hv : v ≤ 4*m+2) :
    (v=0 ∧ assemble m a B P v=2*m) ∨
    (v=1 ∧ assemble m a B P v=2*m+a+3) ∨
    (2≤v ∧ v≤2*m+1 ∧ assemble m a B P v=liftB m (B.getD (v-2) 0) ∧
      assemble m a B P v≤4*m+2 ∧
      (assemble m a B P v<m ∨ 3*m+3≤assemble m a B P v)) ∨
    (2*m+1<v ∧ assemble m a B P v=P.getD (v-(2*m+1)) 0+m ∧
      m≤assemble m a B P v ∧ assemble m a B P v≤3*m+2 ∧
      assemble m a B P v≠2*m ∧ assemble m a B P v≠2*m+a+3) := by
  by_cases h0 : v=0
  · exact Or.inl ⟨h0, by simp [assemble, h0]⟩
  by_cases h1 : v=1
  · exact Or.inr (Or.inl ⟨h1, by simp [assemble, h1]⟩)
  by_cases hsmall : v≤2*m+1
  · have hb := liftB_shape (b_bound hB (i := v-2) (by omega))
    have hf : assemble m a B P v=liftB m (B.getD (v-2) 0) := by
      simp [assemble, h0, h1, hsmall]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hsmall, hf, by omega, by omega⟩))
  · have hb := p_bound ha hP (i := v-(2*m+1)) (by omega)
    have hn := p_noncentral ha hP (i := v-(2*m+1)) (by omega) (by omega)
    have hf : assemble m a B P v=P.getD (v-(2*m+1)) 0+m := by
      simp [assemble, h0, h1, hsmall]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, hf, by omega, by omega, by omega, by omega⟩))

theorem assemble_bound {v : Nat} (hv : v ≤ 4*m+2) : assemble m a B P v≤4*m+2 := by
  have h := assemble_cases ha hB hP hv
  omega

theorem assemble_injective {v w : Nat} (hv : v≤4*m+2) (hw : w≤4*m+2)
    (heq : assemble m a B P v=assemble m a B P w) : v=w := by
  rcases assemble_cases ha hB hP hv with ⟨hv0,hfv⟩ | ⟨hv1,hfv⟩ |
    ⟨hv2,hvB,hfv,hfvb,hfvo⟩ | ⟨hvP,hfv,hfvl,hfvu,hfv0,hfv1⟩ <;>
    rcases assemble_cases ha hB hP hw with ⟨hw0,hfw⟩ | ⟨hw1,hfw⟩ |
    ⟨hw2,hwB,hfw,hfwb,hfwo⟩ | ⟨hwP,hfw,hfwl,hfwu,hfw0,hfw1⟩ <;> try omega
  · have hx := liftB_injective m (B.getD (v-2) 0) (B.getD (w-2) 0) (by omega)
    have hi := graceful_label_injective hB.1 (i := v-2) (j := w-2)
      (by omega) (by omega) hx
    omega
  · have hx : P.getD (v-(2*m+1)) 0=P.getD (w-(2*m+1)) 0 := by omega
    have hi := hole_label_injective hP (by omega) (by omega) (by omega) hx
    omega

theorem assemble_surjective {y : Nat} (hy : y≤4*m+2) :
    ∃ v, v≤4*m+2 ∧ assemble m a B P v=y := by
  by_cases hy0 : y=2*m
  · exact ⟨0, by omega, by simp [assemble, hy0]⟩
  by_cases hy1 : y=2*m+a+3
  · exact ⟨1, by omega, by simp [assemble, hy1]⟩
  by_cases hout : y<m ∨ 3*m+3≤y
  · obtain ⟨x,hx,hxy⟩ := liftB_surjective hy hout
    obtain ⟨i,hi,hix⟩ := graceful_label_coverage hB.1 (x := x) (by omega)
    refine ⟨i+2, by omega, ?_⟩
    simp only [assemble, show ¬ i+2=0 by omega, if_false,
      show ¬ i+2=1 by omega, show i+2≤2*m+1 by omega, if_true,
      Nat.add_sub_cancel, hix, hxy]
  · have hyP : y-m≤2*m+2 := by omega
    have hn : y-m≠m+(a+3) := by omega
    obtain ⟨i,hi,hiy⟩ := hole_label_coverage hP (by omega) hyP hn
    have hi0 : 0<i := by
      have hz : P.getD 0 0=m := hP.2.2.2.1
      by_cases hi0 : i=0
      · rw [hi0,hz] at hiy
        omega
      · omega
    refine ⟨2*m+1+i, by omega, ?_⟩
    simp only [assemble, show ¬ 2*m+1+i=0 by omega, if_false,
      show ¬ 2*m+1+i=1 by omega, show ¬ 2*m+1+i≤2*m+1 by omega,
      Nat.add_sub_cancel_left, hiy]
    omega

theorem assemble_B {i : Nat} (hi : i<2*m) :
    assemble m a B P (i+2)=liftB m (B.getD i 0) := by
  simp [assemble, show ¬ i+2=0 by omega, show ¬ i+2=1 by omega,
    show i+2≤2*m+1 by omega]

theorem assemble_P {i : Nat} (hi : i≤2*m+1) :
    assemble m a B P (if i=0 then 0 else 2*m+1+i)=P.getD i 0+m := by
  by_cases hz : i=0
  · subst i
    change 2*m=P.getD 0 0+m
    rw [hP.2.2.2.1]
    omega
  · simp only [if_neg hz, assemble, show ¬ 2*m+1+i=0 by omega, if_false,
      show ¬ 2*m+1+i=1 by omega, show ¬ 2*m+1+i≤2*m+1 by omega,
      Nat.add_sub_cancel_left]

def difference (m a : Nat) (B P : List Nat) (e : Nat) : Nat :=
  if e=0 then a+3 else if e=1 then 2*m+3
  else if e<2*m+1 then edgeDiff (2*m-1) B (e-2)+(2*m+3)
  else edgeDiff (2*m+1) P (e-(2*m+1))

theorem difference_formula {e : Nat} (he : e<4*m+2) :
    adiff (assemble m a B P (parent (2*m+1) e)) (assemble m a B P (e+1)) =
      difference m a B P e := by
  have hm : 0<m := by omega
  by_cases h0 : e=0
  · subst e
    simp [parent, assemble, difference, adiff]
    omega
  by_cases h1 : e=1
  · subst e
    rw [path_parent (show 1<2*m+1 by omega)]
    have hb0 := assemble_B ha hB hP (i := 0) (by omega)
    have hstart : B.getD 0 0=a := hB.2.2.1
    simp only [Nat.zero_add, hstart, liftB, if_pos ha] at hb0
    rw [hb0]
    simp [assemble, difference, adiff]
    omega
  by_cases hfirst : e<2*m+1
  · rw [path_parent hfirst]
    have hv : e=e-2+2 := by omega
    have hw : e+1=(e-2+1)+2 := by omega
    have hfv : assemble m a B P e=liftB m (B.getD (e-2) 0) := by
      conv => lhs; rw [hv]
      exact assemble_B ha hB hP (by omega)
    have hfw : assemble m a B P (e+1)=liftB m (B.getD (e-2+1) 0) := by
      conv => lhs; rw [hw]
      exact assemble_B ha hB hP (by omega)
    rw [hfv,hfw]
    have hac := hB.2.1 (e-2) (List.mem_range.mpr (by omega))
    rw [path_parent (show e-2<2*m-1 by omega)] at hac
    rw [liftB_difference hm hac]
    simp only [difference, if_neg h0, if_neg h1, if_pos hfirst,
      path_edge B (show e-2<2*m-1 by omega)]
  · let t := e-(2*m+1)
    have ht : t<2*m+1 := by dsimp [t]; omega
    have het : e=(2*m+1)+t := by dsimp [t]; omega
    have hpar : parent (2*m+1) e=(if t=0 then 0 else 2*m+1+t) := by
      rw [het]
      simp [parent, Nat.add_mod, Nat.mod_eq_of_lt ht]
    rw [hpar, assemble_P ha hB hP (by omega)]
    have hchild : assemble m a B P (e+1)=P.getD (t+1) 0+m := by
      have h := assemble_P ha hB hP (i := t+1) (by omega)
      simpa [het, Nat.add_assoc] using h
    rw [hchild, adiff_add]
    simp only [difference, if_neg h0, if_neg h1, if_neg hfirst,
      path_edge P (show e-(2*m+1)<2*m+1 by omega)]
    rfl

theorem difference_cases {e : Nat} (he : e<4*m+2) :
    (e=0 ∧ difference m a B P e=a+3) ∨
    (e=1 ∧ difference m a B P e=2*m+3) ∨
    (2≤e ∧ e<2*m+1 ∧ difference m a B P e=edgeDiff (2*m-1) B (e-2)+(2*m+3) ∧
      2*m+4≤difference m a B P e ∧ difference m a B P e≤4*m+2) ∨
    (2*m+1≤e ∧ difference m a B P e=edgeDiff (2*m+1) P (e-(2*m+1)) ∧
      1≤difference m a B P e ∧ difference m a B P e≤2*m+2 ∧
      difference m a B P e≠a+3) := by
  by_cases h0 : e=0
  · exact Or.inl ⟨h0, by simp [difference,h0]⟩
  by_cases h1 : e=1
  · exact Or.inr (Or.inl ⟨h1, by simp [difference,h1]⟩)
  by_cases hsmall : e<2*m+1
  · have hb := graceful_edge_bound hB.1 (e := e-2) (by omega)
    have heq : difference m a B P e=edgeDiff (2*m-1) B (e-2)+(2*m+3) := by
      simp [difference,h0,h1,hsmall]
    exact Or.inr (Or.inr (Or.inl ⟨by omega,hsmall,heq,by omega,by omega⟩))
  · have hp := hole_edge_bound hP (e := e-(2*m+1)) (by omega)
    have heq : difference m a B P e=edgeDiff (2*m+1) P (e-(2*m+1)) := by
      simp [difference,h0,h1,hsmall]
    exact Or.inr (Or.inr (Or.inr ⟨by omega,heq,by omega,by omega,by omega⟩))

theorem difference_bound {e : Nat} (he : e<4*m+2) :
    1≤difference m a B P e ∧ difference m a B P e≤4*m+2 := by
  have h := difference_cases ha hB hP he
  omega

theorem difference_injective {e d : Nat} (he : e<4*m+2) (hd : d<4*m+2)
    (heq : difference m a B P e=difference m a B P d) : e=d := by
  rcases difference_cases ha hB hP he with ⟨he0,hfe⟩ | ⟨he1,hfe⟩ |
    ⟨he2,heB,hfe,hfel,hfeu⟩ | ⟨heP,hfe,hfel,hfeu,hfen⟩ <;>
    rcases difference_cases ha hB hP hd with ⟨hd0,hfd⟩ | ⟨hd1,hfd⟩ |
    ⟨hd2,hdB,hfd,hfdl,hfdu⟩ | ⟨hdP,hfd,hfdl,hfdu,hfdn⟩ <;> try omega
  · have hi := graceful_edge_injective hB.1 (e := e-2) (d := d-2)
      (by omega) (by omega) (by omega)
    omega
  · have hi := hole_edge_injective hP (e := e-(2*m+1)) (d := d-(2*m+1))
      (by omega) (by omega) (by omega)
    omega

theorem difference_surjective {y : Nat} (hy0 : 1≤y) (hy : y≤4*m+2) :
    ∃ e, e<4*m+2 ∧ difference m a B P e=y := by
  by_cases hyh : y=a+3
  · exact ⟨0, by omega, by simp [difference,hyh]⟩
  by_cases hyb : y=2*m+3
  · exact ⟨1, by omega, by simp [difference,hyb]⟩
  by_cases hbig : 2*m+3<y
  · obtain ⟨e,he,hey⟩ := graceful_edges_coverage hB.1
      (d := y-(2*m+3)) (by omega) (by omega)
    refine ⟨e+2,by omega,?_⟩
    simp only [difference,show ¬ e+2=0 by omega,if_false,show ¬ e+2=1 by omega,
      show e+2<2*m+1 by omega,if_true,Nat.add_sub_cancel,hey]
    omega
  · obtain ⟨e,he,hey⟩ := hole_edge_coverage hP hy0 (by omega) hyh
    refine ⟨2*m+1+e,by omega,?_⟩
    simp only [difference,show ¬ 2*m+1+e=0 by omega,if_false,
      show ¬ 2*m+1+e=1 by omega,show ¬ 2*m+1+e<2*m+1 by omega,
      Nat.add_sub_cancel_left,hey]

def labels (m a : Nat) (B P : List Nat) : List Nat :=
  labelsFrom (4*m+2) (assemble m a B P)

theorem transfer_graceful : Graceful 2 (2*m+1) (labels m a B P) := by
  have hq : 2*(2*m+1)=4*m+2 := by omega
  change Graceful 2 (2*m+1) (labelsFrom (4*m+2) (assemble m a B P))
  rw [← hq]
  apply graceful_of_bijections
  · intro v hv
    have hb := assemble_bound ha hB hP (v := v) (by omega)
    omega
  · intro v w hv hw heq
    exact assemble_injective ha hB hP (by omega) (by omega) heq
  · intro y hy
    obtain ⟨v,hv,hvy⟩ := assemble_surjective ha hB hP (y := y) (by omega)
    exact ⟨v,by omega,hvy⟩
  · intro e he
    rw [difference_formula ha hB hP (by omega)]
    have hb := difference_bound ha hB hP (e := e) (by omega)
    omega
  · intro e d he hd heq
    rw [difference_formula ha hB hP (by omega),difference_formula ha hB hP (by omega)] at heq
    exact difference_injective ha hB hP (by omega) (by omega) heq
  · intro y hy0 hy
    obtain ⟨e,he,hey⟩ := difference_surjective ha hB hP (y := y) hy0 (by omega)
    refine ⟨e,by omega,?_⟩
    rw [difference_formula ha hB hP he,hey]

omit ha hB hP in
theorem labels_getD {i : Nat} (hi : i≤4*m+2) :
    (labels m a B P).getD i 0=assemble m a B P i :=
  labelsFrom_getD (assemble m a B P) hi

theorem labels_difference {e : Nat} (he : e<4*m+2) :
    edgeDiff (2*m+1) (labels m a B P) e=difference m a B P e := by
  have hp := parent_le (2*m+1) e
  unfold edgeDiff
  rw [labels_getD (by omega),labels_getD (by omega)]
  exact difference_formula ha hB hP he

theorem transfer_alpha : Alpha 2 (2*m+1) (2*m) (labels m a B P) := by
  intro e he
  have he' : e<4*m+2 := by have := List.mem_range.mp he; omega
  have hp := parent_le (2*m+1) e
  rw [labels_getD (by omega),labels_getD (by omega)]
  have hm : 0<m := by omega
  by_cases h0 : e=0
  · subst e
    simp [parent,assemble,Crosses]
    omega
  by_cases h1 : e=1
  · subst e
    rw [path_parent (show 1<2*m+1 by omega)]
    have hb0 := assemble_B ha hB hP (i := 0) (by omega)
    have hstart : B.getD 0 0=a := hB.2.2.1
    simp only [Nat.zero_add,hstart,liftB,if_pos ha] at hb0
    rw [hb0]
    simp [assemble,Crosses]
    omega
  by_cases hfirst : e<2*m+1
  · rw [path_parent hfirst]
    have hv : e=e-2+2 := by omega
    have hw : e+1=(e-2+1)+2 := by omega
    have hfv : assemble m a B P e=liftB m (B.getD (e-2) 0) := by
      conv => lhs; rw [hv]
      exact assemble_B ha hB hP (by omega)
    have hfw : assemble m a B P (e+1)=liftB m (B.getD (e-2+1) 0) := by
      conv => lhs; rw [hw]
      exact assemble_B ha hB hP (by omega)
    rw [hfv,hfw]
    have hc := hB.2.1 (e-2) (List.mem_range.mpr (by omega))
    rw [path_parent (show e-2<2*m-1 by omega)] at hc
    exact liftB_crosses hm hc
  · let t := e-(2*m+1)
    have ht : t<2*m+1 := by dsimp [t]; omega
    have het : e=2*m+1+t := by dsimp [t]; omega
    have hpar : parent (2*m+1) e=(if t=0 then 0 else 2*m+1+t) := by
      rw [het]
      simp [parent,Nat.mod_eq_of_lt ht]
    rw [hpar,assemble_P ha hB hP (by omega)]
    have hchild : assemble m a B P (e+1)=P.getD (t+1) 0+m := by
      have h := assemble_P ha hB hP (i := t+1) (by omega)
      simpa [het,Nat.add_assoc] using h
    rw [hchild]
    have hc := hP.2.2.1 t (List.mem_range.mpr (by omega))
    rw [path_parent ht] at hc
    unfold Crosses at *
    omega

theorem transfer_boundary : BoundaryCenter (2*m) (labels m a B P) := by
  left
  rw [labels_getD (by omega)]
  simp [assemble]

theorem transfer_maximum {j : Nat} (hj : j<2*m-1)
    (hmax : edgeDiff (2*m-1) B j=2*m-1) :
    edgeDiff (2*m+1) (labels m a B P) (j+2)=2*(2*m+1) := by
  rw [labels_difference ha hB hP (by omega)]
  simp only [difference,show ¬ j+2=0 by omega,if_false,
    show ¬ j+2=1 by omega,show j+2<2*m+1 by omega,if_true,
    Nat.add_sub_cancel,hmax]
  omega

/-- A balanced path and a matching hole path give an actual two-leg alpha
spider; the maximum edge moves two positions along its first leg. -/
theorem alpha_seed {j : Nat} (hj : j<2*m-1)
    (hmax : edgeDiff (2*m-1) B j=2*m-1) :
    ∃ xs, Graceful 2 (2*m+1) xs ∧ Alpha 2 (2*m+1) (2*m) xs ∧
      BoundaryCenter (2*m) xs ∧ edgeDiff (2*m+1) xs (j+2)=2*(2*m+1) :=
  ⟨labels m a B P,transfer_graceful ha hB hP,transfer_alpha ha hB hP,
    transfer_boundary ha hB hP,transfer_maximum ha hB hP hj hmax⟩

theorem maximum_any_legs {k j : Nat} (hk : 2≤k) (hj : j<2*m-1)
    (hmax : edgeDiff (2*m-1) B j=2*m-1) : MaximumAt k (2*m+1) (j+2) := by
  obtain ⟨xs,hg,hα,hc,he⟩ := alpha_seed ha hB hP hj hmax
  exact alpha_seed_to_any_legs (e := j+2) hk (by omega) hg hα hc (by omega) he

end

end Spider.Transfer
