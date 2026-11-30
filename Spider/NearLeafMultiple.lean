import Spider.BalancedOps

set_option maxHeartbeats 1500000

namespace Spider.Paths.NearLeafMultiple

def label (a i : Nat) : Nat :=
  if i=0 then a else if i=6*a-1 then 4*a
  else if i%2=1 then 3*a+(i-1)/2+(if a≤(i-1)/2 then 1 else 0)
  else 3*a-1-(i-1)/2-(if 2*a-1≤(i-1)/2 then 1 else 0)

def difference (a e : Nat) : Nat :=
  if e=0 then 2*a else if e=6*a-2 then 4*a
  else if e<2*a then e else if e<4*a-1 then e+1 else e+2

theorem label_bound {a i : Nat} (ha : 0<a) (hi : i<6*a) : label a i<6*a := by
  unfold label
  (repeat' split) <;> omega

theorem label_injective {a i j : Nat} (ha : 0<a) (hi : i<6*a) (hj : j<6*a)
    (heq : label a i=label a j) : i=j := by
  unfold label at heq
  (repeat' split at heq) <;> omega

theorem label_surjective {a y : Nat} (ha : 0<a) (hy : y<6*a) :
    ∃ i,i<6*a ∧ label a i=y := by
  by_cases hy0 : y=a
  · exact ⟨0,by omega,by simp [label,hy0]⟩
  by_cases hylast : y=4*a
  · refine ⟨6*a-1,by omega,?_⟩
    simp [label,show ¬6*a-1=0 by omega,hylast]
  by_cases hlo : y<3*a
  · by_cases habove : a<y
    · refine ⟨2*(3*a-1-y)+2,by omega,?_⟩
      unfold label
      (repeat' split) <;> omega
    · refine ⟨2*(3*a-2-y)+2,by omega,?_⟩
      unfold label
      (repeat' split) <;> omega
  · by_cases hbelow : y<4*a
    · refine ⟨2*(y-3*a)+1,by omega,?_⟩
      unfold label
      (repeat' split) <;> omega
    · refine ⟨2*(y-3*a-1)+1,by omega,?_⟩
      unfold label
      (repeat' split) <;> omega

theorem difference_formula {a e : Nat} (ha : 0<a) (he : e<6*a-1) :
    pathDelta (label a) e=difference a e := by
  unfold pathDelta label difference adiff
  (repeat' split) <;> omega

theorem difference_bound {a e : Nat} (ha : 0<a) (he : e<6*a-1) :
    1≤difference a e ∧ difference a e<6*a := by
  unfold difference
  (repeat' split) <;> omega

theorem difference_injective {a e d : Nat} (ha : 0<a) (he : e<6*a-1) (hd : d<6*a-1)
    (heq : difference a e=difference a d) : e=d := by
  unfold difference at heq
  (repeat' split at heq) <;> omega

theorem difference_surjective {a y : Nat} (ha : 0<a) (hy₀ : 1≤y) (hy : y<6*a) :
    ∃ e,e<6*a-1 ∧ difference a e=y := by
  by_cases hfirst : y=2*a
  · exact ⟨0,by omega,by simp [difference,hfirst]⟩
  by_cases hlast : y=4*a
  · refine ⟨6*a-2,by omega,?_⟩
    simp [difference,show ¬6*a-2=0 by omega,hlast]
  by_cases hlo : y<2*a
  · refine ⟨y,by omega,?_⟩
    unfold difference
    (repeat' split) <;> omega
  by_cases hmid : y<4*a
  · refine ⟨y-1,by omega,?_⟩
    unfold difference
    (repeat' split) <;> omega
  · refine ⟨y-2,by omega,?_⟩
    unfold difference
    (repeat' split) <;> omega

theorem crosses {a e : Nat} (ha : 0<a) (he : e<6*a-1) :
    Crosses (3*a-1) (label a e) (label a (e+1)) := by
  unfold label Crosses
  (repeat' split) <;> omega

def witness (a : Nat) (ha : 0<a) : BalancedFn (3*a) a where
  f := label a
  vb := by
    intro i hi
    have hb := label_bound ha (i := i) (by omega)
    omega
  vi := by intro i j hi hj heq; exact label_injective ha (by omega) (by omega) heq
  vs := by
    intro y hy
    obtain ⟨i,hi,hiy⟩ := label_surjective ha (by omega : y<6*a)
    exact ⟨i,by omega,hiy⟩
  eb := by
    intro e he
    rw [difference_formula ha (by omega)]
    have h := difference_bound ha (e := e) (by omega)
    omega
  ei := by
    intro e d he hd heq
    rw [difference_formula ha (by omega),difference_formula ha (by omega)] at heq
    exact difference_injective ha (by omega) (by omega) heq
  es := by
    intro y hy₀ hy
    obtain ⟨e,he,hey⟩ := difference_surjective ha hy₀ (by omega : y<6*a)
    exact ⟨e,by omega,(difference_formula ha he).trans hey⟩
  cross := by intro e he; exact crosses ha (by omega)
  first := by simp [label]
  last := by
    have hi : 2*(3*a)-1=6*a-1 := by omega
    rw [hi]
    simp [label,show ¬6*a-1=0 by omega]
    omega

theorem maximum (a : Nat) (ha : 0<a) : HasBalancedMaximum (3*a) a (6*a-3) := by
  apply balancedMaximum_of_fn (witness a ha) (by omega) (by omega)
  change pathDelta (label a) (6*a-3)=2*(3*a)-1
  rw [difference_formula ha (by omega)]
  unfold difference
  (repeat' split) <;> omega

end Spider.Paths.NearLeafMultiple
