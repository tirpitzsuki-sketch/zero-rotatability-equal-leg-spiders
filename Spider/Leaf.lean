import Spider.Central

/-!
# A graceful labeling with zero at a leaf

Write `h=(k-1)*l`.  The first arm, read from its leaf to the center,
receives the first `l+1` terms of the Walecki sequence for `h+l`.
Its labels occupy the two outer intervals, and its differences are
`h+1,...,h+l`.  A translated or reflected central labeling of the other
`k-1` arms fills the middle interval and supplies differences `1,...,h`.

The proofs below establish both finite bijections and the difference of
every actual parent-child edge.  The final results hold for arbitrary
positive `k` and `l`, including the one-arm case.
-/

namespace Spider.Leaf

def walecki (q i : Nat) : Nat :=
  if i % 2 = 0 then i / 2 else q - i / 2

def embed (h l x : Nat) : Nat :=
  if l % 2 = 0 then l / 2 + x else h + l - l / 2 - x

def assemble (h l : Nat) (f : Nat → Nat) (v : Nat) : Nat :=
  if v ≤ l then walecki (h + l) (l - v) else embed h l (f (v - l))

theorem walecki_bound {h l i : Nat} (hi : i ≤ l) :
    walecki (h+l) i ≤ h+l := by
  unfold walecki
  split <;> omega

theorem walecki_outer {h l i : Nat} (hi : i ≤ l) :
    walecki (h+l) i ≤ l/2 ∨ l/2+h < walecki (h+l) i := by
  unfold walecki
  split <;> omega

theorem walecki_injective {h l i j : Nat} (hi : i ≤ l) (hj : j ≤ l)
    (heq : walecki (h+l) i = walecki (h+l) j) : i=j := by
  unfold walecki at heq
  split at heq <;> split at heq <;> omega

theorem walecki_outer_surjective {h l y : Nat} (hy : y ≤ h+l)
    (hout : y ≤ l/2 ∨ l/2+h < y) :
    ∃ i, i ≤ l ∧ walecki (h+l) i = y := by
  rcases hout with hlo | hhi
  · refine ⟨2*y, by omega, ?_⟩
    have hm : (2*y)%2=0 := by omega
    simp only [walecki, if_pos hm]
    omega
  · refine ⟨2*(h+l-y)+1, by omega, ?_⟩
    have hm : (2*(h+l-y)+1)%2≠0 := by omega
    simp only [walecki, if_neg hm]
    omega

theorem walecki_center (h l : Nat) : walecki (h+l) l = embed h l 0 := by
  unfold walecki embed
  split <;> omega

theorem walecki_step {h l i : Nat} (hi : i < l) :
    adiff (walecki (h+l) (i+1)) (walecki (h+l) i) = h+l-i := by
  unfold walecki adiff
  split <;> split <;> omega

theorem embed_bound {h l x : Nat} (hx : x ≤ h) : embed h l x ≤ h+l := by
  unfold embed
  split <;> omega

theorem embed_middle {h l x : Nat} (hx0 : 0 < x) (hx : x ≤ h) :
    l/2 < embed h l x ∧ embed h l x ≤ l/2+h := by
  unfold embed
  split <;> omega

theorem embed_injective {h l x y : Nat} (hx : x ≤ h) (hy : y ≤ h)
    (heq : embed h l x = embed h l y) : x=y := by
  unfold embed at heq
  split at heq <;> omega

theorem embed_middle_surjective {h l y : Nat}
    (hy0 : l/2 < y) (hy : y ≤ l/2+h) :
    ∃ x, 0 < x ∧ x ≤ h ∧ embed h l x = y := by
  by_cases he : l%2=0
  · refine ⟨y-l/2, by omega, by omega, ?_⟩
    simp only [embed, if_pos he]
    omega
  · refine ⟨h+l-l/2-y, by omega, by omega, ?_⟩
    simp only [embed, if_neg he]
    omega

theorem embed_difference {h l x y : Nat} (hx : x ≤ h) (hy : y ≤ h) :
    adiff (embed h l x) (embed h l y) = adiff x y := by
  unfold embed
  split
  · simp only [Nat.add_comm (l/2)]
    exact adiff_add x y (l/2)
  · exact adiff_complement (by omega) (by omega)

theorem assemble_bijective (h l : Nat) (f : Nat → Nat)
    (hz : f 0 = 0)
    (hb : ∀ v, v ≤ h → f v ≤ h)
    (hi : ∀ v w, v ≤ h → w ≤ h → f v = f w → v=w)
    (hs : ∀ y, y ≤ h → ∃ v, v ≤ h ∧ f v = y) :
    (∀ v, v ≤ h+l → assemble h l f v ≤ h+l) ∧
    (∀ v w, v ≤ h+l → w ≤ h+l → assemble h l f v = assemble h l f w → v=w) ∧
    (∀ y, y ≤ h+l → ∃ v, v ≤ h+l ∧ assemble h l f v = y) := by
  have hpos : ∀ v, 0 < v → v ≤ h → 0 < f v := by
    intro v hv0 hv
    by_cases hp : 0 < f v
    · exact hp
    · have heq : f v = f 0 := by omega
      have := hi v 0 hv (Nat.zero_le h) heq
      omega
  constructor
  · intro v hv
    by_cases hvl : v ≤ l
    · simp only [assemble, if_pos hvl]
      exact walecki_bound (by omega)
    · simp only [assemble, if_neg hvl]
      exact embed_bound (hb (v-l) (by omega))
  constructor
  · intro v w hv hw heq
    by_cases hvl : v ≤ l
    · by_cases hwl : w ≤ l
      · simp only [assemble, if_pos hvl, if_pos hwl] at heq
        have := walecki_injective (h := h) (l := l) (by omega) (by omega) heq
        omega
      · simp only [assemble, if_pos hvl, if_neg hwl] at heq
        have ho := walecki_outer (h := h) (l := l) (i := l-v) (by omega)
        have hm := embed_middle (l := l) (hpos (w-l) (by omega) (by omega))
          (hb (w-l) (by omega))
        omega
    · by_cases hwl : w ≤ l
      · simp only [assemble, if_neg hvl, if_pos hwl] at heq
        have ho := walecki_outer (h := h) (l := l) (i := l-w) (by omega)
        have hm := embed_middle (l := l) (hpos (v-l) (by omega) (by omega))
          (hb (v-l) (by omega))
        omega
      · simp only [assemble, if_neg hvl, if_neg hwl] at heq
        have hem := embed_injective (hb (v-l) (by omega)) (hb (w-l) (by omega)) heq
        have := hi (v-l) (w-l) (by omega) (by omega) hem
        omega
  · intro y hy
    by_cases hout : y ≤ l/2 ∨ l/2+h < y
    · obtain ⟨i, hil, hiy⟩ := walecki_outer_surjective hy hout
      refine ⟨l-i, by omega, ?_⟩
      have hv : l-i ≤ l := by omega
      have hr : l-(l-i)=i := by omega
      simpa only [assemble, if_pos hv, hr] using hiy
    · obtain ⟨x, hx0, hx, hxy⟩ := embed_middle_surjective (h := h) (l := l)
        (y := y) (by omega) (by omega)
      obtain ⟨v, hv, hvx⟩ := hs x hx
      have hv0 : 0 < v := by
        by_cases hvz : v=0
        · rw [hvz, hz] at hvx
          omega
        · omega
      refine ⟨l+v, by omega, ?_⟩
      have hvl : ¬ l+v ≤ l := by omega
      simp only [assemble, if_neg hvl, Nat.add_sub_cancel_left, hvx]
      exact hxy

theorem assemble_zero (h l : Nat) (f : Nat → Nat) :
    assemble h l f 0 = embed h l 0 := by
  simp only [assemble, Nat.zero_le, if_true, Nat.sub_zero]
  exact walecki_center h l

theorem assemble_parent_shift (h l : Nat) (f : Nat → Nat) (d : Nat)
    (hz : f 0 = 0) :
    assemble h l f (parent l (l+d)) = embed h l (f (parent l d)) := by
  have hm : (l+d)%l=d%l := by simp
  by_cases hd : d%l=0
  · have hp : parent l (l+d)=0 := by simp [parent, hm, hd]
    have hp' : parent l d=0 := by simp [parent, hd]
    rw [hp, hp', hz]
    exact assemble_zero h l f
  · have hd0 : 0 < d := by
      by_cases hd' : d=0
      · simp [hd'] at hd
      · omega
    have hp : parent l (l+d)=l+d := by simp [parent, hm, hd]
    have hp' : parent l d=d := by simp [parent, hd]
    rw [hp, hp']
    have hgt : ¬l+d≤l := by omega
    simp only [assemble, if_neg hgt, Nat.add_sub_cancel_left]

theorem assemble_child_shift (h l : Nat) (f : Nat → Nat) (d : Nat) :
    assemble h l f (l+d+1) = embed h l (f (d+1)) := by
  have hgt : ¬ l+d+1 ≤ l := by omega
  have heq : l+d+1-l=d+1 := by omega
  simp only [assemble, if_neg hgt, heq]

theorem assemble_first_difference {h l e : Nat} (f : Nat → Nat) (he : e<l) :
    adiff (assemble h l f (parent l e)) (assemble h l f (e+1)) = h+e+1 := by
  have hp : parent l e=e := by
    unfold parent
    rw [Nat.mod_eq_of_lt he]
    split <;> omega
  rw [hp]
  have he1 : e≤l := by omega
  have he2 : e+1≤l := by omega
  simp only [assemble, if_pos he1, if_pos he2]
  have hs : l-e=(l-(e+1))+1 := by omega
  rw [hs, walecki_step (show l-(e+1)<l by omega)]
  omega

theorem assemble_rest_difference {h l d : Nat} (f : Nat → Nat)
    (hz : f 0=0) (hb : ∀ v, v≤h → f v≤h) (hd : d<h) :
    adiff (assemble h l f (parent l (l+d))) (assemble h l f (l+d+1)) =
      adiff (f (parent l d)) (f (d+1)) := by
  rw [assemble_parent_shift h l f d hz, assemble_child_shift h l f d]
  have hp := parent_le l d
  exact embed_difference (hb _ (by omega)) (hb _ (by omega))

theorem edge_count (k l : Nat) (hk : 0<k) : (k-1)*l+l=k*l := by
  have hh : k-1+1=k := by omega
  have ht := congrArg (fun x => x*l) hh
  simpa only [Nat.add_mul, Nat.one_mul] using ht

def label (k l v : Nat) : Nat :=
  assemble ((k-1)*l) l (Central.label (k-1) l) v

def labels (k l : Nat) : List Nat := labelsFrom (k*l) (label k l)

theorem label_bijective {k l : Nat} (hk : 0<k) (hl : 0<l) :
    (∀ v, v≤k*l → label k l v≤k*l) ∧
    (∀ v w, v≤k*l → w≤k*l → label k l v=label k l w → v=w) ∧
    (∀ y, y≤k*l → ∃ v, v≤k*l ∧ label k l v=y) := by
  have hc := rootGridLabel_bijective hl (Central.vertex_bijection (k-1) l)
  have hf :
      (∀ v, v≤(k-1)*l → Central.label (k-1) l v≤(k-1)*l) ∧
      (∀ v w, v≤(k-1)*l → w≤(k-1)*l →
        Central.label (k-1) l v=Central.label (k-1) l w → v=w) ∧
      (∀ y, y≤(k-1)*l → ∃ v, v≤(k-1)*l ∧ Central.label (k-1) l v=y) := hc
  have h := assemble_bijective ((k-1)*l) l (Central.label (k-1) l)
    (Central.label_zero (k-1) l) hf.1 hf.2.1 hf.2.2
  simpa only [edge_count k l hk, label] using h

theorem difference_formula {k l e : Nat} (hk : 0<k) (hl : 0<l) (he : e<k*l) :
    adiff (label k l (parent l e)) (label k l (e+1)) =
      if e<l then (k-1)*l+e+1
      else flattenGrid l (Central.edgeGrid (k-1) l) (e-l)+1 := by
  by_cases hel : e<l
  · rw [if_pos hel]
    exact assemble_first_difference (Central.label (k-1) l) hel
  · rw [if_neg hel]
    have hq := edge_count k l hk
    have hd : e-l < (k-1)*l := by omega
    have hf := (rootGridLabel_bijective hl (Central.vertex_bijection (k-1) l)).1
    have hb : ∀ v, v≤(k-1)*l → Central.label (k-1) l v≤(k-1)*l := hf
    have hs := assemble_rest_difference (l := l) (d := e-l)
      (Central.label (k-1) l) (Central.label_zero (k-1) l) hb hd
    have heq : l+(e-l)=e := by omega
    rw [heq] at hs
    change adiff (assemble ((k-1)*l) l (Central.label (k-1) l) (parent l e))
      (assemble ((k-1)*l) l (Central.label (k-1) l) (e+1)) = _
    rw [hs]
    exact Central.difference_formula hl hd

theorem leaf_graceful (k l : Nat) (hk : 0<k) (hl : 0<l) :
    Graceful k l (labels k l) := by
  have hq := edge_count k l hk
  have hv := label_bijective hk hl
  have hfl : ∀ d, d<(k-1)*l →
      flattenGrid l (Central.edgeGrid (k-1) l) d < (k-1)*l := by
    intro d hd
    exact flattenGrid_bound hl (Central.edge_bijection (k-1) l) hd
  apply graceful_of_bijections k l (label k l) hv.1 hv.2.1 hv.2.2
  · intro e he
    rw [difference_formula hk hl he]
    split
    · omega
    · have hb := hfl (e-l) (by omega)
      omega
  · intro e d he hd hed
    rw [difference_formula hk hl he, difference_formula hk hl hd] at hed
    by_cases hel : e<l
    · by_cases hdl : d<l
      · simp only [if_pos hel, if_pos hdl] at hed
        omega
      · simp only [if_pos hel, if_neg hdl] at hed
        have hb := hfl (d-l) (by omega)
        omega
    · by_cases hdl : d<l
      · simp only [if_neg hel, if_pos hdl] at hed
        have hb := hfl (e-l) (by omega)
        omega
      · simp only [if_neg hel, if_neg hdl] at hed
        have he' : e-l<(k-1)*l := by omega
        have hd' : d-l<(k-1)*l := by omega
        have hi := flattenGrid_injective hl (Central.edge_bijection (k-1) l)
          he' hd' (by omega :
            flattenGrid l (Central.edgeGrid (k-1) l) (e-l) =
              flattenGrid l (Central.edgeGrid (k-1) l) (d-l))
        omega
  · intro y hy0 hy
    by_cases hyh : y≤(k-1)*l
    · obtain ⟨d, hd, hdy⟩ := flattenGrid_surjective hl
        (Central.edge_bijection (k-1) l) (y := y-1) (by omega)
      refine ⟨l+d, by omega, ?_⟩
      rw [difference_formula hk hl (by omega)]
      have he : ¬l+d<l := by omega
      simp only [if_neg he, Nat.add_sub_cancel_left, hdy]
      omega
    · refine ⟨y-(k-1)*l-1, by omega, ?_⟩
      rw [difference_formula hk hl (by omega)]
      have he : y-(k-1)*l-1<l := by omega
      rw [if_pos he]
      omega

@[simp] theorem label_leaf (k l : Nat) : label k l l=0 := by
  simp [label, assemble, walecki]

theorem leaf_zero (k l : Nat) (hk : 0<k) :
    (labels k l).getD l 0=0 := by
  have hq := edge_count k l hk
  rw [labels, labelsFrom_getD _ (by omega), label_leaf]

theorem leaf_last_maximum (k l : Nat) (hk : 0<k) (hl : 0<l) :
    edgeDiff l (labels k l) (l-1)=k*l := by
  have hq := edge_count k l hk
  have he : l-1<k*l := by omega
  have hp := parent_le l (l-1)
  unfold edgeDiff labels
  rw [labelsFrom_getD _ (by omega), labelsFrom_getD _ (by omega)]
  rw [difference_formula hk hl he, if_pos (show l-1<l by omega)]
  omega

theorem leaf_zeroAt (k l : Nat) (hk : 0<k) (hl : 0<l) : ZeroAt k l l :=
  ⟨labels k l, leaf_graceful k l hk hl, leaf_zero k l hk⟩

theorem leaf_maximumAt (k l : Nat) (hk : 0<k) (hl : 0<l) : MaximumAt k l (l-1) :=
  ⟨labels k l, leaf_graceful k l hk hl, leaf_last_maximum k l hk hl⟩

end Spider.Leaf
