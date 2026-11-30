import Spider.Definitions

namespace Spider.Subdivision

/-- A root and an orientation of the actual spider edges.  `child`
enumerates every nonroot vertex exactly once, while `even` is the
bipartition whose root has even parity. -/
structure Rooting (k l root : Nat) where
  child : Nat → Nat
  even : Nat → Bool
  root_bound : root ≤ k*l
  root_even : even root = true
  opposite : ∀ e, e < k*l → even (parent l e) = !(even (e+1))
  child_endpoint : ∀ e, e < k*l → child e = parent l e ∨ child e = e+1
  child_ne_root : ∀ e, e < k*l → child e ≠ root
  child_injective : ∀ e d, e < k*l → d < k*l → child e = child d → e = d
  child_surjective : ∀ v, v ≤ k*l → v ≠ root → ∃ e, e < k*l ∧ child e = v

theorem Rooting.child_bound {k l root : Nat} (R : Rooting k l root)
    {e : Nat} (he : e < k*l) : R.child e ≤ k*l := by
  have hp := parent_le l e
  rcases R.child_endpoint e he with h | h <;> omega

end Spider.Subdivision
