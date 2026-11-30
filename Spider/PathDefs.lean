import Spider.Semantics

namespace Spider.Paths

/-- A balanced alpha path on `0,...,2*n-1`, with prescribed endpoints. -/
def Balanced (n s : Nat) (xs : List Nat) : Prop :=
  Graceful 1 (2*n-1) xs ∧ Alpha 1 (2*n-1) (n-1) xs ∧
  xs.getD 0 0 = s ∧ xs.getD (2*n-1) 0 = n+s

instance (n s : Nat) (xs : List Nat) : Decidable (Balanced n s xs) := by
  unfold Balanced
  infer_instance

def HasBalanced (n s : Nat) : Prop := ∃ xs, Balanced n s xs

/-- Odd-order alpha path on `0,...,2*n`. -/
def Odd (n u : Nat) (xs : List Nat) : Prop :=
  Graceful 1 (2*n) xs ∧ Alpha 1 (2*n) n xs ∧
  xs.getD 0 0 = u ∧ xs.getD (2*n) 0 = n-u

instance (n u : Nat) (xs : List Nat) : Decidable (Odd n u xs) := by
  unfold Odd
  infer_instance

def HasOdd (n u : Nat) : Prop := ∃ xs, Odd n u xs

/-- The hole-path proposition used by the spider transfer.  Both erased
integers and all multiplicities are part of the statement. -/
def Hole (m h : Nat) (xs : List Nat) : Prop :=
  xs.Perm ((List.range (2*m+3)).erase (m+h)) ∧
  (edgeDiffs 1 (2*m+1) xs).Perm ((List.range' 1 (2*m+2)).erase h) ∧
  Alpha 1 (2*m+1) m xs ∧ xs.getD 0 0 = m ∧
  xs.getD (2*m+1) 0 = 2*m+3-h

instance (m h : Nat) (xs : List Nat) : Decidable (Hole m h xs) := by
  unfold Hole
  infer_instance

def HasHole (m h : Nat) : Prop := ∃ xs, Hole m h xs

theorem path_parent {l e : Nat} (he : e < l) : parent l e = e := by
  by_cases hz : e=0
  · simp [hz, parent]
  · simp [parent, Nat.mod_eq_of_lt he, hz]

theorem path_edge {l e : Nat} (xs : List Nat) (he : e < l) :
    edgeDiff l xs e = adiff (xs.getD e 0) (xs.getD (e+1) 0) := by
  simp [edgeDiff, path_parent he]

end Spider.Paths
