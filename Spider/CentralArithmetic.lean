import Std

/-!
# Bounded arithmetic permutations for the central-zero construction

Both pairs below are inverse maps on the indicated natural-number intervals.
The proofs use the full parameter domains, including odd/even interval sizes.
-/

namespace Spider.CentralArithmetic

def depthPerm (l r : Nat) : Nat :=
  if r % 2 = 0 then l - 1 - r / 2 else r / 2

def depthUnperm (l s : Nat) : Nat :=
  if s < l / 2 then 2 * s + 1 else 2 * (l - 1 - s)

theorem depthPerm_bound (l r : Nat) (hr : r < l) : depthPerm l r < l := by
  dsimp [depthPerm]
  split <;> omega

theorem depthUnperm_bound (l s : Nat) (hs : s < l) : depthUnperm l s < l := by
  dsimp [depthUnperm]
  split <;> omega

theorem depthUnperm_depthPerm (l r : Nat) (hr : r < l) :
    depthUnperm l (depthPerm l r) = r := by
  dsimp [depthUnperm, depthPerm]
  split <;> split <;> omega

theorem depthPerm_depthUnperm (l s : Nat) (hs : s < l) :
    depthPerm l (depthUnperm l s) = s := by
  dsimp [depthUnperm, depthPerm]
  split <;> split <;> omega

theorem depthPerm_injective (l r s : Nat) (hr : r < l) (hs : s < l)
    (heq : depthPerm l r = depthPerm l s) : r = s := by
  have h := congrArg (depthUnperm l) heq
  rw [depthUnperm_depthPerm l r hr, depthUnperm_depthPerm l s hs] at h
  exact h

theorem depthUnperm_injective (l r s : Nat) (hr : r < l) (hs : s < l)
    (heq : depthUnperm l r = depthUnperm l s) : r = s := by
  have h := congrArg (depthPerm l) heq
  rw [depthPerm_depthUnperm l r hr, depthPerm_depthUnperm l s hs] at h
  exact h

theorem depthPerm_surjective (l s : Nat) (hs : s < l) :
    ∃ r : Nat, r < l ∧ depthPerm l r = s := by
  exact ⟨depthUnperm l s, depthUnperm_bound l s hs, depthPerm_depthUnperm l s hs⟩

def armFold (k a : Nat) : Nat :=
  if 2 * a < k then k - 2 * a - 1 else 2 * a - k

def armUnfold (k b : Nat) : Nat :=
  if (k + b) % 2 = 0 then (k + b) / 2 else (k - 1 - b) / 2

theorem armFold_bound (k a : Nat) (ha : a < k) : armFold k a < k := by
  dsimp [armFold]
  split <;> omega

theorem armUnfold_bound (k b : Nat) (hb : b < k) : armUnfold k b < k := by
  dsimp [armUnfold]
  split <;> omega

theorem armUnfold_armFold (k a : Nat) (ha : a < k) :
    armUnfold k (armFold k a) = a := by
  dsimp [armFold, armUnfold]
  split <;> split <;> omega

theorem armFold_armUnfold (k b : Nat) (hb : b < k) :
    armFold k (armUnfold k b) = b := by
  dsimp [armFold, armUnfold]
  split <;> split <;> omega

theorem armFold_injective (k a b : Nat) (ha : a < k) (hb : b < k)
    (heq : armFold k a = armFold k b) : a = b := by
  have h := congrArg (armUnfold k) heq
  rw [armUnfold_armFold k a ha, armUnfold_armFold k b hb] at h
  exact h

theorem armUnfold_injective (k a b : Nat) (ha : a < k) (hb : b < k)
    (heq : armUnfold k a = armUnfold k b) : a = b := by
  have h := congrArg (armFold k) heq
  rw [armFold_armUnfold k a ha, armFold_armUnfold k b hb] at h
  exact h

theorem armFold_surjective (k b : Nat) (hb : b < k) :
    ∃ a : Nat, a < k ∧ armFold k a = b := by
  exact ⟨armUnfold k b, armUnfold_bound k b hb, armFold_armUnfold k b hb⟩

end Spider.CentralArithmetic
