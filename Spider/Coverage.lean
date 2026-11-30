import Std

/-!
# Integer coverage for the equal-leg spider construction

This file proves the integer arithmetic and parameter reduction in the supplied
construction.  It does not assert that a balanced path or a spider labeling
exists.  The last theorems deliberately take the required construction results
as explicit hypotheses.  In particular, zero-rotatability is never substituted
for the stronger maximum-edge property in a doubling hypothesis.

All finite calculations use kernel-checked `decide`; all infinite arithmetic
statements are proved by `omega` or induction.  There are no axioms or sorrys.
-/

namespace Spider.Coverage

/-! ## The D7 seed intervals and the large odd-length prefix -/

def prefixRounds (M : Int) : Int := (M + 15) / 21

def prefixSix (M : Int) : Int := 12 * (M / 7) - 8

def prefixLower (M : Int) : Int := 2 * M - 12 - 14 * prefixRounds M

def prefixEnd (M : Int) : Int := 2 * M - 2 * prefixRounds M

theorem prefix_round_bounds (M : Int) :
    21 * prefixRounds M ≤ M + 15 ∧
      M + 15 < 21 * (prefixRounds M + 1) := by
  dsimp [prefixRounds]
  omega

/-- Every index in the claimed D7 interval has a seed and an iteration count. -/
theorem d7_index_coverage (r j : Int) (_hr : 0 ≤ r)
    (hj₀ : 2 ≤ j) (hj₁ : j ≤ 13 + 12 * r) :
    ∃ t j₀ : Int, 0 ≤ t ∧ t ≤ r ∧ 2 ≤ j₀ ∧ j₀ ≤ 13 ∧
      j = j₀ + 12 * t := by
  refine ⟨(j - 2) / 12, (j - 2) % 12 + 2, ?_⟩
  omega

/-- The dual anchor-2 seeds also give a whole interval, not one residue class. -/
theorem d7_anchor2_index_coverage (r j : Int) (_hr : 0 ≤ r)
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ 12 + 12 * r) :
    ∃ t j₀ : Int, 0 ≤ t ∧ t ≤ r ∧ 1 ≤ j₀ ∧ j₀ ≤ 12 ∧
      j = j₀ + 12 * t := by
  refine ⟨(j - 1) / 12, (j - 1) % 12 + 1, ?_⟩
  omega

theorem d7_tail_increment (r t : Int) (_ht₀ : 0 ≤ t) (ht₁ : t ≤ r) :
    7 * (r - t) = 0 ∨ 7 ≤ 7 * (r - t) := by
  omega

/-- All side conditions of the anchor-5 prepend and P call for M ≥ 53. -/
theorem prefix_construction_conditions (M : Int) (hM : 53 ≤ M) :
    3 ≤ prefixRounds M ∧
      14 * prefixRounds M + 11 ≤ M ∧
      3 ≤ M - 7 * prefixRounds M ∧
      3 * (M - 7 * prefixRounds M) ≤ 2 * M + 5 ∧
      M ≠ 2 * (M - 7 * prefixRounds M) - 3 := by
  dsimp [prefixRounds]
  omega

theorem prefix_prepend_conditions (M : Int) (hM : 53 ≤ M) :
    let r := prefixRounds M
    let s := 8 + 7 * r
    let u := M - s
    s - 5 ≤ u ∧ 0 ≤ u ∧
      5 + u + 3 = M - 7 * r := by
  have h := prefix_construction_conditions M hM
  dsimp
  omega

theorem prefix_index_translation (M e : Int)
    (he₀ : prefixLower M ≤ e) (he₁ : e < prefixEnd M) :
    let u := M - (8 + 7 * prefixRounds M)
    let j := e - 2 * u - 2
    2 ≤ j ∧ j ≤ 13 + 12 * prefixRounds M ∧ e = j + 2 * u + 2 := by
  dsimp [prefixLower, prefixEnd] at *
  omega

/-- The old prefix and the new transferred interval meet for every M ≥ 30. -/
theorem six_prefix_overlap (M : Int) (hM : 30 ≤ M) :
    prefixLower M ≤ prefixSix M := by
  dsimp [prefixLower, prefixSix, prefixRounds]
  omega

theorem combined_prefix_of_intervals (P : Int → Prop) (M : Int)
    (hM : 53 ≤ M)
    (hold : ∀ e, 0 ≤ e → e < prefixSix M → P e)
    (hnew : ∀ e, prefixLower M ≤ e → e < prefixEnd M → P e) :
    ∀ e, 0 ≤ e → e < prefixEnd M → P e := by
  intro e he₀ he₁
  by_cases he : e < prefixSix M
  · exact hold e he₀ he
  · have hoverlap := six_prefix_overlap M (by omega)
    exact hnew e (by omega) he₁

/-! ## Maximal parity-constrained tail parameters and the seam -/

/-- Greatest integer ≤ A in the parity class of p. -/
def parityFloor (A p : Int) : Int := A - (A - p) % 2

theorem parity_floor_spec (A p : Int) :
    A - 1 ≤ parityFloor A p ∧ parityFloor A p ≤ A ∧
      (parityFloor A p - p) % 2 = 0 := by
  dsimp [parityFloor]
  omega

theorem parity_floor_greatest (A p v : Int) (hv : v ≤ A)
    (hparity : (v - p) % 2 = 0) : v ≤ parityFloor A p := by
  dsimp [parityFloor]
  omega

def evenTailLast (M : Int) : Int :=
  parityFloor ((M - 24) / 10) (M / 2)

def oddTailLast (M : Int) : Int :=
  parityFloor ((M - 23) / 6) ((M - 3) / 2)

def evenTailStart (M : Int) : Int := 2 * M - 2 * evenTailLast M - 4

def oddTailStart (M : Int) : Int := 2 * M - 2 * oddTailLast M - 3

theorem even_tail_parameter_spec (M : Int) (hM : 53 ≤ M)
    (heven : M % 2 = 0) :
    2 ≤ evenTailLast M ∧
      (evenTailLast M - M / 2) % 2 = 0 ∧
      10 * evenTailLast M + 24 ≤ M ∧
      M < 10 * evenTailLast M + 44 := by
  dsimp [evenTailLast, parityFloor]
  omega

theorem odd_tail_parameter_spec (M : Int) (hM : 53 ≤ M)
    (hodd : M % 2 = 1) :
    2 ≤ oddTailLast M ∧
      (oddTailLast M - (M - 3) / 2) % 2 = 0 ∧
      6 * oddTailLast M + 23 ≤ M ∧
      M < 6 * oddTailLast M + 35 := by
  dsimp [oddTailLast, parityFloor]
  omega

theorem even_tail_last_greatest (M v : Int) (hv : 10 * v + 24 ≤ M)
    (hparity : (v - M / 2) % 2 = 0) : v ≤ evenTailLast M := by
  exact parity_floor_greatest ((M - 24) / 10) (M / 2) v (by omega) hparity

theorem odd_tail_last_greatest (M v : Int) (hv : 6 * v + 23 ≤ M)
    (hparity : (v - (M - 3) / 2) % 2 = 0) : v ≤ oddTailLast M := by
  exact parity_floor_greatest ((M - 23) / 6) ((M - 3) / 2) v (by omega) hparity

theorem even_seam_from_gap (M V : Int) (hM : 41 ≤ M)
    (hgap : M < 10 * V + 44) :
    prefixRounds M ≤ V + 2 ∧ 2 * M - 2 * V - 4 ≤ prefixEnd M := by
  dsimp [prefixRounds, prefixEnd]
  omega

theorem odd_seam_from_gap (M V : Int) (hM : 39 ≤ M)
    (hgap : M < 6 * V + 35) :
    prefixRounds M ≤ V + 1 ∧ 2 * M - 2 * V - 3 ≤ prefixEnd M := by
  dsimp [prefixRounds, prefixEnd]
  omega

theorem even_prefix_tail_overlap (M : Int) (hM : 53 ≤ M)
    (heven : M % 2 = 0) : evenTailStart M ≤ prefixEnd M := by
  have hv := even_tail_parameter_spec M hM heven
  exact (even_seam_from_gap M (evenTailLast M) (by omega) hv.2.2.2).2

theorem odd_prefix_tail_overlap (M : Int) (hM : 53 ≤ M)
    (hodd : M % 2 = 1) : oddTailStart M ≤ prefixEnd M := by
  have hv := odd_tail_parameter_spec M hM hodd
  exact (odd_seam_from_gap M (oddTailLast M) (by omega) hv.2.2.2).2

/-- Four-edge blocks in one parity class contain every index up to the terminal
region.  The witnesses are given by integer division, not finite enumeration. -/
theorem four_block_coverage (A V e : Int)
    (he₀ : A - 2 * V - 3 ≤ e) (he₁ : e ≤ A - 6) :
    ∃ v ε : Int, 2 ≤ v ∧ v ≤ V ∧ (v - V) % 2 = 0 ∧
      0 ≤ ε ∧ ε ≤ 3 ∧ e = A - 2 * v - ε := by
  let v := parityFloor ((A - e) / 2) V
  refine ⟨v, A - e - 2 * v, ?_⟩
  dsimp [v, parityFloor]
  omega

theorem even_tail_index_coverage (M e : Int) (hM : 53 ≤ M)
    (heven : M % 2 = 0) (he₀ : evenTailStart M ≤ e) (_he₁ : e ≤ 2 * M) :
    2 * M - 6 ≤ e ∨
      ∃ v ε : Int, 2 ≤ v ∧ 10 * v + 24 ≤ M ∧
        (v - M / 2) % 2 = 0 ∧ 0 ≤ ε ∧ ε ≤ 3 ∧
        e = 2 * M - 2 * v - 1 - ε := by
  by_cases hterminal : 2 * M - 6 ≤ e
  · exact Or.inl hterminal
  · right
    have hv := even_tail_parameter_spec M hM heven
    obtain ⟨v, ε, hv₀, hv₁, hp, hε₀, hε₁, heq⟩ :=
      four_block_coverage (2 * M - 1) (evenTailLast M) e
        (by dsimp [evenTailStart] at he₀; omega) (by omega)
    refine ⟨v, ε, hv₀, ?_, ?_, hε₀, hε₁, ?_⟩ <;> omega

theorem odd_tail_index_coverage (M e : Int) (hM : 53 ≤ M)
    (hodd : M % 2 = 1) (he₀ : oddTailStart M ≤ e) (_he₁ : e ≤ 2 * M) :
    2 * M - 6 ≤ e ∨
      ∃ v ε : Int, 2 ≤ v ∧ 6 * v + 23 ≤ M ∧
        (v - (M - 3) / 2) % 2 = 0 ∧ 0 ≤ ε ∧ ε ≤ 3 ∧
        e = 2 * M - 2 * v - ε := by
  by_cases hterminal : 2 * M - 6 ≤ e
  · exact Or.inl hterminal
  · right
    have hv := odd_tail_parameter_spec M hM hodd
    obtain ⟨v, ε, hv₀, hv₁, hp, hε₀, hε₁, heq⟩ :=
      four_block_coverage (2 * M) (oddTailLast M) e
        (by dsimp [oddTailStart] at he₀; omega) (by omega)
    exact ⟨v, ε, hv₀, by omega, by omega, hε₀, hε₁, by omega⟩

/-- A proof of the two supplied interval construction hypotheses really covers
every radial edge at every M ≥ 53. -/
theorem all_large_odd_edges_of_intervals (P : Int → Prop) (M : Int)
    (hM : 53 ≤ M)
    (hprefix : ∀ e, 0 ≤ e → e < prefixEnd M → P e)
    (hevenTail : M % 2 = 0 → ∀ e, evenTailStart M ≤ e → e ≤ 2 * M → P e)
    (hoddTail : M % 2 = 1 → ∀ e, oddTailStart M ≤ e → e ≤ 2 * M → P e) :
    ∀ e, 0 ≤ e → e ≤ 2 * M → P e := by
  intro e he₀ he₁
  by_cases hpre : e < prefixEnd M
  · exact hprefix e he₀ hpre
  · by_cases hparity : M % 2 = 0
    · have hoverlap := even_prefix_tail_overlap M hM hparity
      exact hevenTail hparity e (by omega) he₁
    · have hodd : M % 2 = 1 := by omega
      have hoverlap := odd_prefix_tail_overlap M hM hodd
      exact hoddTail hodd e (by omega) he₁

/-! ## The finite bridge 39 ≤ M ≤ 52 -/

def anchor2Rounds (M : Int) : Int := (M + 6) / 21

def anchor2Lower (M : Int) : Int := 2 * M - 13 - 14 * anchor2Rounds M

def anchor2End (M : Int) : Int := 2 * M - 1 - 2 * anchor2Rounds M

theorem anchor2_construction_conditions (M : Int) (hM : 42 ≤ M) :
    14 * anchor2Rounds M + 14 ≤ M ∧
      3 ≤ M - 3 - 7 * anchor2Rounds M ∧
      3 * (M - 3 - 7 * anchor2Rounds M) ≤ 2 * M + 5 ∧
      M ≠ 2 * (M - 3 - 7 * anchor2Rounds M) - 3 := by
  dsimp [anchor2Rounds]
  omega

theorem anchor2_six_prefix_overlap (M : Int) (hM : 42 ≤ M) :
    anchor2Lower M ≤ prefixSix M := by
  dsimp [anchor2Lower, anchor2Rounds, prefixSix]
  omega

theorem bridge_39_47 (M : Int) (hM₀ : 39 ≤ M) (hM₁ : M ≤ 47) :
    prefixRounds M = 2 ∧
      14 * prefixRounds M + 11 ≤ M ∧
      prefixLower M ≤ prefixSix M ∧
      prefixEnd M = 2 * M - 4 := by
  dsimp [prefixRounds, prefixLower, prefixSix, prefixEnd]
  omega

theorem bridge_48_52 (M : Int) (hM₀ : 48 ≤ M) (hM₁ : M ≤ 52) :
    anchor2Rounds M = 2 ∧
      14 * anchor2Rounds M + 14 ≤ M ∧
      anchor2Lower M ≤ prefixSix M ∧
      anchor2End M = 2 * M - 5 := by
  dsimp [anchor2Rounds, anchor2Lower, prefixSix, anchor2End]
  omega

theorem small_bridge_edges (P : Int → Prop) (M : Int)
    (hM₀ : 39 ≤ M) (hM₁ : M ≤ 52)
    (hfirst : M ≤ 47 → ∀ e, 0 ≤ e → e < 2 * M - 4 → P e)
    (hfirstTail : M ≤ 47 → ∀ e, 2 * M - 4 ≤ e → e ≤ 2 * M → P e)
    (hsecond : 48 ≤ M → ∀ e, 0 ≤ e → e < 2 * M - 5 → P e)
    (hsecondTail : 48 ≤ M → ∀ e, 2 * M - 6 ≤ e → e ≤ 2 * M → P e) :
    ∀ e, 0 ≤ e → e ≤ 2 * M → P e := by
  intro e he₀ he₁
  by_cases hfirstRange : M ≤ 47
  · by_cases he : e < 2 * M - 4
    · exact hfirst hfirstRange e he₀ he
    · exact hfirstTail hfirstRange e (by omega) he₁
  · have hsecondRange : 48 ≤ M := by omega
    by_cases he : e < 2 * M - 5
    · exact hsecond hsecondRange e he₀ he
    · exact hsecondTail hsecondRange e (by omega) he₁

/-- Complete interval assembly for all odd lengths at least 79.  Each
construction premise remains explicit; no path existence is asserted here. -/
theorem all_odd_edges_of_interval_hypotheses (P : Int → Int → Prop)
    (hfirst : ∀ M, 39 ≤ M → M ≤ 47 →
      ∀ e, 0 ≤ e → e < 2 * M - 4 → P M e)
    (hfirstTail : ∀ M, 39 ≤ M → M ≤ 47 →
      ∀ e, 2 * M - 4 ≤ e → e ≤ 2 * M → P M e)
    (hsecond : ∀ M, 48 ≤ M → M ≤ 52 →
      ∀ e, 0 ≤ e → e < 2 * M - 5 → P M e)
    (hsecondTail : ∀ M, 48 ≤ M → M ≤ 52 →
      ∀ e, 2 * M - 6 ≤ e → e ≤ 2 * M → P M e)
    (hprefix : ∀ M, 53 ≤ M →
      ∀ e, 0 ≤ e → e < prefixEnd M → P M e)
    (hevenTail : ∀ M, 53 ≤ M → M % 2 = 0 →
      ∀ e, evenTailStart M ≤ e → e ≤ 2 * M → P M e)
    (hoddTail : ∀ M, 53 ≤ M → M % 2 = 1 →
      ∀ e, oddTailStart M ≤ e → e ≤ 2 * M → P M e)
    (M : Int) (hM : 39 ≤ M) : ∀ e, 0 ≤ e → e ≤ 2 * M → P M e := by
  by_cases hsmall : M ≤ 52
  · apply small_bridge_edges (P M) M hM hsmall
    · exact fun h => hfirst M hM h
    · exact fun h => hfirstTail M hM h
    · exact fun h => hsecond M h hsmall
    · exact fun h => hsecondTail M h hsmall
  · have hlarge : 53 ≤ M := by omega
    exact all_large_odd_edges_of_intervals (P M) M hlarge
      (hprefix M hlarge) (hevenTail M hlarge) (hoddTail M hlarge)

theorem large_odd_length_parameter (a : Nat) (ha : 79 ≤ a) (hodd : a % 2 = 1) :
    ∃ M : Nat, 39 ≤ M ∧ a = 2 * M + 1 := by
  exact ⟨a / 2, by omega, by omega⟩

/-! ## The 33 strong odd cores and the six one-final-tripling cores -/

def strongCores : List Nat :=
  [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31,
   35, 37, 41, 43, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69,
   71, 73, 77]

def tripleCores : List Nat := [21, 27, 33, 39, 45, 75]

def StrongCore (a : Nat) : Prop := a ∈ strongCores

def TripleCore (a : Nat) : Prop := a ∈ tripleCores

theorem finite_core_counts : strongCores.length = 33 ∧ tripleCores.length = 6 := by
  decide

theorem finite_core_nodup : strongCores.Nodup ∧ tripleCores.Nodup := by
  decide

theorem strong_core_properties (a : Nat) (ha : StrongCore a) :
    0 < a ∧ a < 79 ∧ a % 2 = 1 := by
  simp only [StrongCore, strongCores, List.mem_cons, List.not_mem_nil, or_false] at ha
  omega

theorem odd_core_classification (a : Nat) (ha : 0 < a) (hodd : a % 2 = 1) :
    79 ≤ a ∨ StrongCore a ∨ TripleCore a := by
  simp only [StrongCore, strongCores, TripleCore, tripleCores,
    List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem core_classes_disjoint (a : Nat) (ha : StrongCore a) : ¬ TripleCore a := by
  simp only [StrongCore, strongCores, TripleCore, tripleCores,
    List.mem_cons, List.not_mem_nil, or_false] at *
  omega

theorem triple_core_source (a : Nat) (ha : TripleCore a) :
    ∃ b : Nat, StrongCore b ∧ a = 3 * b := by
  simp only [TripleCore, tripleCores, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h
  · exact ⟨7, by simp [StrongCore, strongCores], by omega⟩
  · exact ⟨9, by simp [StrongCore, strongCores], by omega⟩
  · exact ⟨11, by simp [StrongCore, strongCores], by omega⟩
  · exact ⟨13, by simp [StrongCore, strongCores], by omega⟩
  · exact ⟨15, by simp [StrongCore, strongCores], by omega⟩
  · exact ⟨25, by simp [StrongCore, strongCores], by omega⟩

/-! ## Correct order of parameter reduction

The maximum-edge predicate is called `Strong`, and the zero-rotatable predicate
is called `Zero`.  The assumptions below are deliberately distinct.  These are
conditional assembly theorems, not proofs of the construction assumptions.
-/

theorem exists_odd_part (n : Nat) (hn : 0 < n) :
    ∃ r a : Nat, 0 < a ∧ a % 2 = 1 ∧ n = 2 ^ r * a := by
  revert hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hn, hodd, by simp⟩
    · have heven : n % 2 = 0 := by omega
      have hhalf : n / 2 < n := by omega
      have hhalfpos : 0 < n / 2 := by omega
      obtain ⟨r, a, ha, hodd, hfactor⟩ := ih (n / 2) hhalf hhalfpos
      refine ⟨r + 1, a, ha, hodd, ?_⟩
      calc
        n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ r * a) := by rw [hfactor]
        _ = 2 ^ (r + 1) * a := by
          simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm]

theorem doubling_iterate (Strong : Nat → Prop)
    (hdouble : ∀ n, 0 < n → Strong n → Strong (2 * n))
    (a : Nat) (ha₀ : 0 < a) (ha : Strong a) (r : Nat) : Strong (2 ^ r * a) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    have hnext := hdouble (2 ^ r * a) (Nat.mul_pos (Nat.two_pow_pos r) ha₀) ih
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hnext

/-- Conditional arithmetic assembly: all doublings precede any final tripling. -/
theorem zero_of_construction_hypotheses (Strong Zero : Nat → Prop)
    (hbase : ∀ a, 0 < a → a % 2 = 1 → (79 ≤ a ∨ StrongCore a) → Strong a)
    (hdouble : ∀ n, 0 < n → Strong n → Strong (2 * n))
    (hzero : ∀ n, 0 < n → Strong n → Zero n)
    (htriple : ∀ n, 0 < n → Strong n → Zero (3 * n))
    (n : Nat) (hn : 0 < n) : Zero n := by
  obtain ⟨r, a, ha, hodd, hfactor⟩ := exists_odd_part n hn
  rcases odd_core_classification a ha hodd with hlarge | hcore | htrip
  · rw [hfactor]
    exact hzero _ (Nat.mul_pos (Nat.two_pow_pos r) ha) (doubling_iterate Strong hdouble a ha
      (hbase a ha hodd (Or.inl hlarge)) r)
  · rw [hfactor]
    exact hzero _ (Nat.mul_pos (Nat.two_pow_pos r) ha) (doubling_iterate Strong hdouble a ha
      (hbase a ha hodd (Or.inr hcore)) r)
  · obtain ⟨b, hb, hab⟩ := triple_core_source a htrip
    have hbprops := strong_core_properties b hb
    have hstrong := hbase b hbprops.1 hbprops.2.2 (Or.inr hb)
    have hdoubled := doubling_iterate Strong hdouble b hbprops.1 hstrong r
    have hresult := htriple (2 ^ r * b) (Nat.mul_pos (Nat.two_pow_pos r) hbprops.1) hdoubled
    have hnform : n = 3 * (2 ^ r * b) := by
      rw [hfactor, hab]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hnform]
    exact hresult

/-- An explicit conditional assembly for all positive leg counts and lengths.
The single-leg path case is separate from the k ≥ 2 construction assumptions. -/
theorem all_parameters_of_construction_hypotheses
    (Strong Zero : Nat → Nat → Prop)
    (hpath : ∀ n, 0 < n → Zero 1 n)
    (hbase : ∀ k, 2 ≤ k → ∀ a, 0 < a → a % 2 = 1 →
      (79 ≤ a ∨ StrongCore a) → Strong k a)
    (hdouble : ∀ k, 2 ≤ k → ∀ n, 0 < n → Strong k n → Strong k (2 * n))
    (hzero : ∀ k, 2 ≤ k → ∀ n, 0 < n → Strong k n → Zero k n)
    (htriple : ∀ k, 2 ≤ k → ∀ n, 0 < n → Strong k n → Zero k (3 * n))
    (k n : Nat) (hk : 0 < k) (hn : 0 < n) : Zero k n := by
  by_cases hk₁ : k = 1
  · subst k
    exact hpath n hn
  · have hk₂ : 2 ≤ k := by omega
    exact zero_of_construction_hypotheses (Strong k) (Zero k)
      (hbase k hk₂) (hdouble k hk₂) (hzero k hk₂) (htriple k hk₂) n hn

end Spider.Coverage
