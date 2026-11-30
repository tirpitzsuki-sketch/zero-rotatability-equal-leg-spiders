import Spider.FiniteBijection

namespace Spider

theorem block_lt {k l a r : Nat} (ha : a < k) (hr : r < l) :
    a*l+r < k*l := by
  have h := Nat.mul_le_mul_right l (show a+1 ≤ k by omega)
  rw [Nat.add_mul] at h
  simp only [Nat.one_mul] at h
  omega

theorem block_div {l a r : Nat} (hl : 0 < l) (hr : r < l) :
    (a*l+r)/l = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right r a hl, Nat.div_eq_of_lt hr]
  simp

theorem block_mod {l a r : Nat} (hr : r < l) :
    (a*l+r)%l = r := by
  simp [Nat.mod_eq_of_lt hr]

theorem block_unique {l a b r s : Nat} (hl : 0 < l) (hr : r < l) (hs : s < l)
    (h : a*l+r = b*l+s) : a=b ∧ r=s := by
  have hd := congrArg (fun x => x/l) h
  have hm := congrArg (fun x => x%l) h
  dsimp at hd hm
  rw [block_div hl hr, block_div hl hs] at hd
  rw [block_mod hr, block_mod hs] at hm
  exact ⟨hd, hm⟩

theorem block_reconstruct (l e : Nat) : (e/l)*l+e%l = e := by
  simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div e l

def InGrid (k l : Nat) (p : Nat × Nat) : Prop := p.1 < k ∧ p.2 < l

structure GridBijection (k l : Nat) (F G : Nat × Nat → Nat × Nat) : Prop where
  forward : ∀ p, InGrid k l p → InGrid k l (F p)
  backward : ∀ p, InGrid k l p → InGrid k l (G p)
  left_inverse : ∀ p, InGrid k l p → G (F p) = p
  right_inverse : ∀ p, InGrid k l p → F (G p) = p

def flattenGrid (l : Nat) (F : Nat × Nat → Nat × Nat) (e : Nat) : Nat :=
  let p := F (e/l,e%l)
  p.1*l+p.2

theorem divmod_inGrid {k l e : Nat} (hl : 0 < l) (he : e < k*l) :
    InGrid k l (e/l,e%l) := by
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr he, Nat.mod_lt e hl⟩

theorem flattenGrid_bound {k l : Nat} {F G : Nat × Nat → Nat × Nat}
    (hl : 0 < l) (h : GridBijection k l F G) {e : Nat} (he : e < k*l) :
    flattenGrid l F e < k*l := by
  have hp := h.forward _ (divmod_inGrid hl he)
  exact block_lt hp.1 hp.2

theorem flattenGrid_injective {k l : Nat} {F G : Nat × Nat → Nat × Nat}
    (hl : 0 < l) (h : GridBijection k l F G) {e d : Nat}
    (he : e < k*l) (hd : d < k*l) (hed : flattenGrid l F e = flattenGrid l F d) : e=d := by
  have hpe := divmod_inGrid hl he
  have hpd := divmod_inGrid hl hd
  have hfe := h.forward _ hpe
  have hfd := h.forward _ hpd
  have hparts := block_unique hl hfe.2 hfd.2 hed
  have hpair : F (e/l,e%l) = F (d/l,d%l) := Prod.ext hparts.1 hparts.2
  have heq := congrArg G hpair
  rw [h.left_inverse _ hpe, h.left_inverse _ hpd] at heq
  have hflat := congrArg (fun p : Nat×Nat => p.1*l+p.2) heq
  simpa only [block_reconstruct] using hflat

theorem flattenGrid_surjective {k l : Nat} {F G : Nat × Nat → Nat × Nat}
    (hl : 0 < l) (h : GridBijection k l F G) {y : Nat} (hy : y < k*l) :
    ∃ e, e < k*l ∧ flattenGrid l F e = y := by
  let p := (y/l,y%l)
  have hp : InGrid k l p := divmod_inGrid hl hy
  let a := G p
  have ha : InGrid k l a := h.backward _ hp
  refine ⟨a.1*l+a.2, block_lt ha.1 ha.2, ?_⟩
  unfold flattenGrid
  rw [block_div hl ha.2, block_mod ha.2]
  have hf : F a = p := h.right_inverse p hp
  rw [hf]
  exact block_reconstruct l y

def rootGridLabel (l : Nat) (F : Nat × Nat → Nat × Nat) (v : Nat) : Nat :=
  if v = 0 then 0 else flattenGrid l F (v-1)+1

@[simp] theorem rootGridLabel_zero (l : Nat) (F : Nat × Nat → Nat × Nat) :
    rootGridLabel l F 0 = 0 := by simp [rootGridLabel]

theorem rootGridLabel_block {l a r : Nat} (hl : 0 < l) (hr : r < l)
    (F : Nat × Nat → Nat × Nat) :
    rootGridLabel l F (a*l+r+1) = (F (a,r)).1*l+(F (a,r)).2+1 := by
  simp only [rootGridLabel, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false]
  simp only [Nat.add_sub_cancel, flattenGrid, block_div hl hr, block_mod hr]

theorem rootGridLabel_bijective {k l : Nat} {F G : Nat × Nat → Nat × Nat}
    (hl : 0 < l) (h : GridBijection k l F G) :
    (∀ v, v ≤ k*l → rootGridLabel l F v ≤ k*l) ∧
    (∀ v w, v ≤ k*l → w ≤ k*l → rootGridLabel l F v = rootGridLabel l F w → v=w) ∧
    (∀ y, y ≤ k*l → ∃ v, v ≤ k*l ∧ rootGridLabel l F v = y) := by
  constructor
  · intro v hv
    by_cases hz : v=0
    · simp [rootGridLabel, hz]
    · have hb := flattenGrid_bound hl h (e := v-1) (by omega)
      simp only [rootGridLabel, if_neg hz]
      omega
  constructor
  · intro v w hv hw heq
    by_cases hv0 : v=0
    · by_cases hw0 : w=0
      · omega
      · simp [rootGridLabel, hv0, hw0] at heq
    · by_cases hw0 : w=0
      · simp [rootGridLabel, hv0, hw0] at heq
      · simp only [rootGridLabel, if_neg hv0, if_neg hw0] at heq
        have hi := flattenGrid_injective hl h (e := v-1) (d := w-1)
          (by omega) (by omega) (by omega)
        omega
  · intro y hy
    by_cases hy0 : y=0
    · exact ⟨0, Nat.zero_le _, by simp [hy0]⟩
    · obtain ⟨e, he, hey⟩ := flattenGrid_surjective hl h (y := y-1) (by omega)
      refine ⟨e+1, by omega, ?_⟩
      simp [rootGridLabel, hey]
      omega

theorem graceful_from_grids {k l : Nat} {F G E H : Nat × Nat → Nat × Nat}
    (hl : 0 < l) (hv : GridBijection k l F G) (he : GridBijection k l E H)
    (hd : ∀ e, e < k*l →
      adiff (rootGridLabel l F (parent l e)) (rootGridLabel l F (e+1)) =
        flattenGrid l E e+1) :
    Graceful k l (labelsFrom (k*l) (rootGridLabel l F)) := by
  have hb := rootGridLabel_bijective hl hv
  apply graceful_of_bijections k l _ hb.1 hb.2.1 hb.2.2
  · intro e he'
    rw [hd e he']
    have hb' := flattenGrid_bound hl he he'
    omega
  · intro e d he' hd' hed
    rw [hd e he', hd d hd'] at hed
    exact flattenGrid_injective hl he he' hd' (by omega)
  · intro y hy1 hyq
    obtain ⟨e, he', hey⟩ := flattenGrid_surjective hl he (y := y-1) (by omega)
    refine ⟨e, he', ?_⟩
    rw [hd e he', hey]
    omega

end Spider
