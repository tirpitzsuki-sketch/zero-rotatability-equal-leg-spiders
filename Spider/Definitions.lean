import Std

/-!
# Equal-leg spiders and graceful labels

There are `k*l+1` vertices. Vertex `0` is the center. Vertex
`a*l+d`, for `a<k` and `1≤d≤l`, is at depth `d` on arm `a`.
Edge `e<k*l` joins `parent l e` to `e+1`.

`List.Perm` expresses exact multiplicity, not just set containment.
All definitions below concern actual edges of this spider.
-/

namespace Spider

def adiff (a b : Nat) : Nat := (a - b) + (b - a)

@[simp] theorem adiff_self (a : Nat) : adiff a a = 0 := by
  simp [adiff]

theorem adiff_comm (a b : Nat) : adiff a b = adiff b a := by
  simp [adiff, Nat.add_comm]

theorem adiff_of_le {a b : Nat} (h : a ≤ b) : adiff a b = b - a := by
  unfold adiff
  omega

theorem adiff_of_ge {a b : Nat} (h : b ≤ a) : adiff a b = a - b := by
  unfold adiff
  omega

theorem adiff_add (a b t : Nat) : adiff (a+t) (b+t) = adiff a b := by
  unfold adiff
  omega

theorem adiff_complement {a b q : Nat} (ha : a ≤ q) (hb : b ≤ q) :
    adiff (q-a) (q-b) = adiff a b := by
  unfold adiff
  omega

theorem max_edge_endpoints {a b q : Nat}
    (ha : a ≤ q) (hb : b ≤ q) (h : adiff a b = q) :
    (a = 0 ∧ b = q) ∨ (a = q ∧ b = 0) := by
  unfold adiff at h
  omega

def parent (l e : Nat) : Nat := if e % l = 0 then 0 else e

def edgeDiff (l : Nat) (labels : List Nat) (e : Nat) : Nat :=
  adiff (labels.getD (parent l e) 0) (labels.getD (e+1) 0)

def edgeDiffs (k l : Nat) (labels : List Nat) : List Nat :=
  (List.range (k*l)).map (edgeDiff l labels)

def Graceful (k l : Nat) (labels : List Nat) : Prop :=
  labels.Perm (List.range (k*l+1)) ∧
  (edgeDiffs k l labels).Perm (List.range' 1 (k*l))

instance (k l : Nat) (labels : List Nat) : Decidable (Graceful k l labels) :=
  inferInstanceAs (Decidable (_ ∧ _))

def ZeroAt (k l v : Nat) : Prop :=
  ∃ labels : List Nat, Graceful k l labels ∧ labels.getD v 0 = 0

def ZeroRotatable (k l : Nat) : Prop :=
  ∀ v : Nat, v ≤ k*l → ZeroAt k l v

def MaximumAt (k l e : Nat) : Prop :=
  ∃ labels : List Nat, Graceful k l labels ∧ edgeDiff l labels e = k*l

def StronglyGraceful (k l : Nat) : Prop :=
  ∀ e : Nat, e < k*l → MaximumAt k l e

def Crosses (cut a b : Nat) : Prop :=
  (a ≤ cut ∧ cut < b) ∨ (b ≤ cut ∧ cut < a)

instance (cut a b : Nat) : Decidable (Crosses cut a b) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

def Alpha (k l cut : Nat) (labels : List Nat) : Prop :=
  ∀ e ∈ List.range (k*l),
    Crosses cut (labels.getD (parent l e) 0) (labels.getD (e+1) 0)

instance (k l cut : Nat) (labels : List Nat) : Decidable (Alpha k l cut labels) :=
  inferInstanceAs (Decidable (∀ e ∈ List.range (k*l), _))

def BoundaryCenter (cut : Nat) (labels : List Nat) : Prop :=
  labels.getD 0 0 = cut ∨ labels.getD 0 0 = cut+1

instance (cut : Nat) (labels : List Nat) : Decidable (BoundaryCenter cut labels) :=
  inferInstanceAs (Decidable (_ ∨ _))

def EqualLegConjecture : Prop :=
  ∀ k l : Nat, 0 < k → 0 < l → ZeroRotatable k l

theorem parent_le (l e : Nat) : parent l e ≤ e := by
  unfold parent
  split <;> omega

theorem parent_zero {l : Nat} : parent l 0 = 0 := by
  simp [parent]

theorem graceful_length {k l : Nat} {labels : List Nat}
    (h : Graceful k l labels) : labels.length = k*l+1 := by
  simpa using h.1.length_eq

end Spider
