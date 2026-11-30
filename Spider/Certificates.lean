import Spider.Definitions

/-!
# Finite certificates, with propositional semantics

A certificate labels the *actual* two-arm spider.  `Graceful` checks
permutations, including multiplicity, of the vertex labels and the edge
differences obtained with `parent`.  `Alpha` checks every actual edge.

The executable verifier is `decide` applied to this same proposition.  Its
soundness theorem uses the kernel's ordinary Boolean reflection principle.
Every supplied certificate is proved with `by decide` in the data modules.
No external evaluation result is accepted as a proof.
-/

namespace Spider

structure Certificate where
  length : Nat
  edge : Nat
  cut : Nat
  labels : List Nat
  deriving Repr, DecidableEq

namespace Certificate

def key (c : Certificate) : Nat × Nat := (c.length, c.edge)

def Valid (c : Certificate) : Prop :=
  0 < c.length ∧
  1 ≤ c.edge ∧ c.edge + 1 < c.length ∧
  c.cut < 2 * c.length ∧
  Graceful 2 c.length c.labels ∧
  Alpha 2 c.length c.cut c.labels ∧
  BoundaryCenter c.cut c.labels ∧
  ((c.labels.getD c.edge 0 = 0 ∧
      c.labels.getD (c.edge + 1) 0 = 2 * c.length) ∨
    (c.labels.getD c.edge 0 = 2 * c.length ∧
      c.labels.getD (c.edge + 1) 0 = 0))

instance (c : Certificate) : Decidable c.Valid := by
  unfold Valid
  infer_instance

def check (c : Certificate) : Bool := decide c.Valid

theorem check_sound {c : Certificate} (h : c.check = true) : c.Valid :=
  of_decide_eq_true h

theorem check_complete {c : Certificate} (h : c.Valid) : c.check = true :=
  decide_eq_true h

theorem check_iff (c : Certificate) : c.check = true ↔ c.Valid :=
  ⟨check_sound, check_complete⟩

theorem valid_graceful {c : Certificate} (h : c.Valid) :
    Graceful 2 c.length c.labels := by
  rcases h with ⟨_, _, _, _, hg, _, _, _⟩
  exact hg

theorem valid_vertex_count {c : Certificate} (h : c.Valid) :
    c.labels.length = 2 * c.length + 1 :=
  graceful_length (valid_graceful h)

theorem valid_alpha {c : Certificate} (h : c.Valid) :
    Alpha 2 c.length c.cut c.labels := by
  rcases h with ⟨_, _, _, _, _, ha, _, _⟩
  exact ha

theorem valid_boundary_center {c : Certificate} (h : c.Valid) :
    BoundaryCenter c.cut c.labels := by
  rcases h with ⟨_, _, _, _, _, _, hb, _⟩
  exact hb

/-- The checked first-arm edge really has the largest edge difference. -/
theorem valid_maximum_edge {c : Certificate} (h : c.Valid) :
    edgeDiff c.length c.labels c.edge = 2 * c.length := by
  rcases h with ⟨_, he, hi, _, _, _, _, hm⟩
  have hp : parent c.length c.edge = c.edge := by
    unfold parent
    have helt : c.edge < c.length := by omega
    have hne : c.edge ≠ 0 := by omega
    simp [Nat.mod_eq_of_lt helt, hne]
  rcases hm with hm | hm
  · unfold edgeDiff
    rw [hp, hm.1, hm.2]
    simp [adiff]
  · unfold edgeDiff
    rw [hp, hm.1, hm.2]
    simp [adiff]

theorem valid_maximumAt {c : Certificate} (h : c.Valid) :
    MaximumAt 2 c.length c.edge :=
  ⟨c.labels, valid_graceful h, valid_maximum_edge h⟩

/-- Full semantic conclusion, retaining the alpha cut and center boundary. -/
theorem valid_alpha_maximum {c : Certificate} (h : c.Valid) :
    ∃ labels : List Nat, ∃ cut : Nat,
      Graceful 2 c.length labels ∧ Alpha 2 c.length cut labels ∧
      BoundaryCenter cut labels ∧
      edgeDiff c.length labels c.edge = 2 * c.length :=
  ⟨c.labels, c.cut, valid_graceful h, valid_alpha h,
    valid_boundary_center h, valid_maximum_edge h⟩

end Certificate

/-- Data and its kernel-checked proof travel together. -/
abbrev CheckedCertificate := { c : Certificate // c.Valid }

end Spider
