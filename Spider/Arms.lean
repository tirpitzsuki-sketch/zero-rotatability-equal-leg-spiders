import Spider.Grid
import Spider.Central

namespace Spider.Arms

def swap (a b x : Nat) : Nat := if x=a then b else if x=b then a else x

theorem swap_involutive (a b x : Nat) : swap a b (swap a b x) = x := by
  unfold swap
  repeat first | split | omega

theorem swap_bound {k a b x : Nat} (ha : a < k) (hb : b < k) (hx : x < k) :
    swap a b x < k := by
  unfold swap
  split <;> (try split) <;> omega

def grid (a b : Nat) (p : Nat×Nat) : Nat×Nat := (swap a b p.1,p.2)

theorem grid_bijection {k l a b : Nat} (ha : a < k) (hb : b < k) :
    GridBijection k l (grid a b) (grid a b) := by
  constructor
  · intro p hp
    exact ⟨swap_bound ha hb hp.1, hp.2⟩
  · intro p hp
    exact ⟨swap_bound ha hb hp.1, hp.2⟩
  · intro p _
    apply Prod.ext
    · exact swap_involutive a b p.1
    · rfl
  · intro p _
    apply Prod.ext
    · exact swap_involutive a b p.1
    · rfl

def vertex (l a b : Nat) : Nat → Nat := rootGridLabel l (grid a b)
def edge (l a b : Nat) : Nat → Nat := flattenGrid l (grid a b)

theorem child_compat (l a b e : Nat) : vertex l a b (e+1) = edge l a b e+1 := by
  simp [vertex, edge, rootGridLabel]

theorem parent_compat {l a b e : Nat} (hl : 0 < l) :
    vertex l a b (parent l e) = parent l (edge l a b e) := by
  have hr : e%l < l := Nat.mod_lt e hl
  have hform : edge l a b e = swap a b (e/l)*l+e%l := rfl
  by_cases hz : e%l=0
  · simp [parent, hz, vertex, hform, rootGridLabel]
  · have hp : parent l e = e := by simp [parent, hz]
    rw [hp, hform]
    have hre : e = (e/l)*l+(e%l-1)+1 := by
      have := block_reconstruct l e
      omega
    have hv : vertex l a b e = swap a b (e/l)*l+e%l := by
      conv => lhs; rw [hre]
      unfold vertex
      rw [rootGridLabel_block hl (show e%l-1<l by omega)]
      dsimp [grid]
      omega
    rw [hv]
    simp [parent, block_mod hr, hz]

def relabel (k l a b : Nat) (labels : List Nat) : List Nat :=
  labelsFrom (k*l) (fun v => labels.getD (vertex l a b v) 0)

theorem relabel_difference {k l a b : Nat} (hl : 0 < l)
    (labels : List Nat) {e : Nat} (he : e < k*l) :
    edgeDiff l (relabel k l a b labels) e = edgeDiff l labels (edge l a b e) := by
  have hp := parent_le l e
  unfold edgeDiff relabel
  rw [labelsFrom_getD _ (by omega), labelsFrom_getD _ (by omega)]
  rw [parent_compat hl, child_compat]

theorem relabel_graceful {k l a b : Nat} (hl : 0 < l)
    (ha : a < k) (hb : b < k) {labels : List Nat} (hg : Graceful k l labels) :
    Graceful k l (relabel k l a b labels) := by
  have hgri := grid_bijection (l := l) ha hb
  have hvi := rootGridLabel_bijective hl hgri
  have hed : ∀ e, e < k*l →
      adiff (labels.getD (vertex l a b (parent l e)) 0)
        (labels.getD (vertex l a b (e+1)) 0) = edgeDiff l labels (edge l a b e) := by
    intro e _
    rw [parent_compat hl, child_compat]
    rfl
  apply graceful_of_bijections
  · intro v hv
    exact graceful_label_bound hg (hvi.1 v hv)
  · intro v w hv hw heq
    have hi := graceful_label_injective hg (hvi.1 v hv) (hvi.1 w hw) heq
    exact hvi.2.1 v w hv hw hi
  · intro y hy
    obtain ⟨i, hi, hiy⟩ := graceful_label_coverage hg hy
    obtain ⟨v, hv, hvi'⟩ := hvi.2.2 i hi
    exact ⟨v, hv, by simpa [vertex, hvi'] using hiy⟩
  · intro e he
    rw [hed e he]
    exact graceful_edge_bound hg (flattenGrid_bound hl hgri he)
  · intro e d he hd heq
    rw [hed e he, hed d hd] at heq
    have hmap := graceful_edge_injective hg (flattenGrid_bound hl hgri he)
      (flattenGrid_bound hl hgri hd) heq
    exact flattenGrid_injective hl hgri he hd hmap
  · intro y hy1 hyq
    obtain ⟨i, hi, hiy⟩ := graceful_edges_coverage hg hy1 hyq
    obtain ⟨e, he, hei⟩ := flattenGrid_surjective hl hgri hi
    refine ⟨e, he, ?_⟩
    rw [hed e he]
    change edgeDiff l labels (flattenGrid l (grid a b) e) = y
    rw [hei, hiy]

theorem maximum_to_arm {k l a d : Nat} (hk : 0 < k) (hl : 0 < l)
    (ha : a < k) (hd : d < l) (hm : MaximumAt k l d) : MaximumAt k l (a*l+d) := by
  obtain ⟨labels, hg, hm⟩ := hm
  refine ⟨relabel k l 0 a labels, relabel_graceful hl hk ha hg, ?_⟩
  rw [relabel_difference hl labels (block_lt ha hd)]
  have heq : edge l 0 a (a*l+d) = d := by
    unfold edge flattenGrid grid
    rw [block_div hl hd, block_mod hd]
    simp [swap]
    split <;> simp_all
  rw [heq]
  exact hm

theorem radial_implies_strong {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (h : ∀ d, d < l → MaximumAt k l d) : StronglyGraceful k l := by
  intro e he
  have ha := (Nat.div_lt_iff_lt_mul hl).mpr he
  have hd := Nat.mod_lt e hl
  have hm := maximum_to_arm hk hl ha hd (h (e%l) hd)
  simpa only [block_reconstruct] using hm

theorem stars_zero_rotatable (k : Nat) (hk : 0 < k) : ZeroRotatable k 1 := by
  apply strong_implies_zero hk (by decide)
  apply radial_implies_strong hk (by decide)
  intro d hd
  have : d=0 := by omega
  subst d
  exact Central.central_maximumAt k 1 hk (by decide)

end Spider.Arms
