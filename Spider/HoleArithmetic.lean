import Std

/-!
# Arithmetic domain of the missing-label path construction

This module formalizes integer domains, interval seams, collision equations,
and recursive parameter legality from `independent_hole_review.md` and the
corresponding current source files.  It does not postulate the existence of
any path.  Conditional assembly theorems expose every path-construction rule
as an argument; proving those rules for lists is a separate obligation.
-/

namespace Spider.HoleArithmetic

def Admissible (m h : Int) : Prop :=
  3 ≤ h ∧ (3 * h) / 2 - 2 ≤ m ∧ m ≠ 2 * h - 3

theorem admissible_iff_linear (m h : Int) :
    Admissible m h ↔ 3 ≤ h ∧ 3 * h ≤ 2 * m + 5 ∧ m ≠ 2 * h - 3 := by
  dsimp [Admissible]
  omega

theorem endpoint_collision_iff (m h : Int) :
    2 * m + 3 - h = m + h ↔ m = 2 * h - 3 := by
  omega

theorem admissible_label_bounds (m h : Int) (hA : Admissible m h) :
    2 ≤ m ∧ h - 2 ≤ m ∧ m < m + h ∧ m + h ≤ 2 * m + 2 ∧
      m < 2 * m + 3 - h ∧ 2 * m + 3 - h ≤ 2 * m + 2 ∧
      2 * m + 3 - h ≠ m + h := by
  dsimp [Admissible] at hA
  omega

theorem critical_odd_admissible (b : Int) (hb : 1 ≤ b) :
    Admissible (3 * b - 1) (2 * b + 1) := by
  dsimp [Admissible]
  omega

theorem critical_even_admissible (b : Int) (hb : 2 ≤ b) :
    Admissible (3 * b - 2) (2 * b) := by
  dsimp [Admissible]
  omega

theorem upper_threshold_identity (h : Int) :
    (5 * h) / 2 - 2 = ((3 * h) / 2 - 2) + h := by
  omega

theorem upper_extension_parameters (m h : Int) (hh : 3 ≤ h)
    (hm : (5 * h) / 2 - 2 ≤ m) :
    let t := m - ((3 * h) / 2 - 2)
    h ≤ t ∧ 1 ≤ t ∧ 0 ≤ t - h ∧ t - h < t ∧
      ((3 * h) / 2 - 2) + t = m := by
  dsimp
  omega

/-! ## Near-critical strips and their adjacent left bands -/

def oddNearUpper (b : Int) : Int := (7 * b - 4) / 2
def oddLeftLower (b : Int) : Int := 4 * b + 2 - (b + 7) / 2
def evenNearUpper (b : Int) : Int := (7 * b - 6) / 2
def evenLeftLower (b : Int) : Int := 4 * b - (b + 5) / 2

theorem odd_seam_identity (b : Int) : oddLeftLower b = oddNearUpper b + 1 := by
  dsimp [oddLeftLower, oddNearUpper]
  omega

theorem even_seam_identity (b : Int) : evenLeftLower b = evenNearUpper b + 1 := by
  dsimp [evenLeftLower, evenNearUpper]
  omega

theorem odd_near_parameterization (b m : Int) :
    (3 * b - 1 ≤ m ∧ m ≤ oddNearUpper b) ↔
      ∃ x : Int, 0 ≤ x ∧ 2 * x + 2 ≤ b ∧ m = 3 * b - 1 + x := by
  dsimp [oddNearUpper]
  constructor
  · intro hm
    exact ⟨m - (3 * b - 1), by omega⟩
  · intro ⟨x, hx⟩
    omega

theorem even_near_parameterization (b m : Int) :
    (3 * b - 2 ≤ m ∧ m ≤ evenNearUpper b) ↔
      ∃ x : Int, 0 ≤ x ∧ 2 * x + 2 ≤ b ∧ m = 3 * b - 2 + x := by
  dsimp [evenNearUpper]
  constructor
  · intro hm
    exact ⟨m - (3 * b - 2), by omega⟩
  · intro ⟨x, hx⟩
    omega

theorem odd_near_no_collision (b x : Int) (hx : 0 ≤ x) (hb : 2 * x + 2 ≤ b) :
    3 * b - 1 + x ≠ 4 * b - 1 := by
  omega

theorem even_near_no_collision (b x : Int) (hx : 0 ≤ x) (hb : 2 * x + 2 ≤ b) :
    3 * b - 2 + x ≠ 4 * b - 3 := by
  omega

theorem odd_near_tool_parameters (b x : Int) (hx : 0 ≤ x)
    (hb : 2 * x + 2 ≤ b) :
    1 ≤ b - x - 1 ∧ x < b - x - 1 ∧
      1 ≤ b + x ∧ 0 ≤ b - 1 ∧ b - 1 < b + x := by
  omega

/-- Both potentially forbidden ordinary-path inputs coincide at (b,x)=(4,1). -/
theorem even_near_unique_exception (b x : Int) (hx : 1 ≤ x)
    (hb : 2 * x + 2 ≤ b) :
    (2 * (b - 2) = b + x - 1 ↔ b = 4 ∧ x = 1) ∧
      ((b = 4 ∧ x + 1 = 2) ↔ b = 4 ∧ x = 1) ∧
      ((b = 4 ∧ x = 1) ↔ (3 * b - 2 + x = 11 ∧ 2 * b = 8)) := by
  omega

theorem even_near_tool_parameters (b x : Int) (hx : 1 ≤ x)
    (hb : 2 * x + 2 ≤ b) (hexc : ¬ (b = 4 ∧ x = 1)) :
    2 ≤ x + 1 ∧ 2 * (x + 1) ≤ b ∧ ¬ (b = 4 ∧ x + 1 = 2) ∧
      1 ≤ b + x - 1 ∧ 0 ≤ b - 2 ∧ b - 2 ≤ b + x - 1 ∧
      2 * (b - 2) ≠ b + x - 1 := by
  omega

theorem odd_left_parameter_iff (b m : Int) (hb : 2 ≤ b) :
    (oddLeftLower b ≤ m ∧ m ≤ 4 * b - 2) ↔
      (4 ≤ 4 * b + 2 - m ∧
        2 * (4 * b + 2 - m) - 7 ≤ b ∧ (4 * b + 2 - m) - 2 ≤ b) := by
  dsimp [oddLeftLower]
  omega

theorem even_left_parameter_iff (b m : Int) :
    (evenLeftLower b ≤ m ∧ m ≤ 4 * b - 4) ↔
      (4 ≤ 4 * b - m ∧ 2 * (4 * b - m) - 5 ≤ b) := by
  dsimp [evenLeftLower]
  omega

theorem odd_right_parameter_iff (b m : Int) :
    (4 * b ≤ m ∧ m ≤ 5 * b) ↔
      (4 * b + 2 - m ≤ 2 ∧ 2 - (4 * b + 2 - m) ≤ b) := by
  omega

theorem even_right_parameter_iff (b m : Int) :
    (4 * b - 2 ≤ m ∧ m ≤ 5 * b - 4) ↔
      (4 * b - m ≤ 2 ∧ 4 - (4 * b - m) ≤ b) := by
  omega

theorem even_right_boundary_iff (b c : Int) :
    b = 3 - c ↔ 4 * b - c = 5 * b - 3 := by
  omega

/-- The odd near strip, left strip, single forbidden point, and right/upper
strips account for every integer.  The b=1 critical point is explicit. -/
theorem odd_band_coverage (b m : Int) (hb : 1 ≤ b) (hm : 3 * b - 1 ≤ m)
    (hcollision : m ≠ 4 * b - 1) :
    (b = 1 ∧ m = 2) ∨
      (2 ≤ b ∧ 3 * b - 1 ≤ m ∧ m ≤ oddNearUpper b) ∨
      (2 ≤ b ∧ oddLeftLower b ≤ m ∧ m ≤ 4 * b - 2) ∨
      (4 * b ≤ m ∧ m ≤ 5 * b) ∨ 5 * b ≤ m := by
  dsimp [oddNearUpper, oddLeftLower]
  omega

/-- The separate even boundary point 5b-3 is retained rather than assigned to
the ordinary right-band formula.  This includes b=2, when the left band is empty. -/
theorem even_band_coverage (b m : Int) (_hb : 2 ≤ b) (hm : 3 * b - 2 ≤ m)
    (hcollision : m ≠ 4 * b - 3) :
    (3 * b - 2 ≤ m ∧ m ≤ evenNearUpper b) ∨
      (evenLeftLower b ≤ m ∧ m ≤ 4 * b - 4) ∨
      (4 * b - 2 ≤ m ∧ m ≤ 5 * b - 4) ∨
      m = 5 * b - 3 ∨ 5 * b - 2 ≤ m := by
  dsimp [evenNearUpper, evenLeftLower]
  omega

/-! ## Side conditions of the four bands and the direct collision formulas -/

theorem odd_left_tool_parameters (b c : Int) (_hb : 2 ≤ b) (hc : 4 ≤ c)
    (h₁ : 2 * c - 7 ≤ b) (h₂ : c - 2 ≤ b) :
    1 ≤ b + c - 4 ∧ 0 ≤ 2 * c - 8 ∧ 2 * c - 8 ≤ b + c - 4 ∧
      (2 * (2 * c - 8) = b + c - 4 ↔ b = 3 * c - 12) ∧
      (b = 3 * c - 12 → 5 ≤ c) ∧
      0 ≤ 2 * b + 5 - 2 * c ∧
      (2 * b + 5 - 2 * c) + 1 + (b + c - 4) = (3 * b + 3 - c) - 1 := by
  omega

theorem even_left_tool_parameters (b c : Int) (_hb : 2 ≤ b) (hc : 4 ≤ c)
    (hbc : 2 * c - 5 ≤ b) :
    1 ≤ b + c - 4 ∧ 0 ≤ b - c + 3 ∧ b - c + 3 < b + c - 4 ∧
      1 ≤ b + 6 - 2 * c ∧
      (2 * b + 5 - 2 * c) + (b + c - 4) - 1 = (3 * b + 1 - c) - 1 := by
  omega

theorem odd_right_tool_parameters (b c : Int) (hb : 1 ≤ b) (hc : c ≤ 2)
    (hbc : 2 - c ≤ b) :
    1 ≤ b + 2 - c ∧ 0 ≤ 4 - 2 * c ∧ 4 - 2 * c ≤ b + 2 - c ∧
      (2 * (4 - 2 * c) = b + 2 - c ↔ b = 6 - 3 * c) ∧
      (b = 6 - 3 * c → c ≤ 1) ∧
      (2 * b - 1) + 1 + (b + 2 - c) = (3 * b + 3 - c) - 1 := by
  omega

theorem even_right_tool_parameters (b c : Int) (_hb : 2 ≤ b) (hc : c ≤ 2)
    (hbc : 4 - c ≤ b) :
    1 ≤ b + 2 - c ∧ 0 ≤ b + c - 3 ∧ b + c - 3 < b + 2 - c ∧
      1 ≤ b + c - 3 ∧
      (2 * b - 1) + (b + 2 - c) - 1 = (3 * b + 1 - c) - 1 := by
  omega

theorem even_right_boundary_parameters (b : Int) (hb : 2 ≤ b) :
    1 ≤ 2 * b - 1 ∧ 0 < 2 * b - 1 ∧
      6 * b - 3 < 7 * b - 3 ∧ 7 * b - 3 < 8 * b - 3 ∧
      6 * b - 2 ≤ 8 * b - 3 := by
  omega

theorem left_collision_parameters (c : Int) (hc : 5 ≤ c) :
    let u := 2 * c - 8
    let b := 3 * u / 2
    2 ≤ u ∧ u % 2 = 0 ∧ b = 3 * c - 12 ∧
      0 ≤ u - 1 ∧ 0 ≤ 3 * u - 2 ∧ 3 * u - 1 = (3 * u - 2) + 1 := by
  dsimp
  omega

theorem right_collision_parameters (c : Int) (hc : c ≤ 1) :
    let u := 4 - 2 * c
    let b := 3 * u / 2
    2 ≤ u ∧ u % 2 = 0 ∧ b = 6 - 3 * c ∧
      1 ≤ b ∧ 0 ≤ u - 2 ∧ u - 2 < b := by
  dsimp
  omega

/-- Conditional assembly of the P classification.  `P` may be instantiated by
an actual path-existence predicate only after all nine construction hypotheses
have separately been proved for that predicate. -/
theorem hole_of_band_hypotheses (P : Int → Int → Prop)
    (hthree : P 2 3)
    (hoddNear : ∀ b, 2 ≤ b → ∀ m, 3 * b - 1 ≤ m → m ≤ oddNearUpper b →
      P m (2 * b + 1))
    (hoddLeft : ∀ b, 2 ≤ b → ∀ c, 4 ≤ c → 2 * c - 7 ≤ b → c - 2 ≤ b →
      P (4 * b + 2 - c) (2 * b + 1))
    (hoddRight : ∀ b, 1 ≤ b → ∀ c, c ≤ 2 → 2 - c ≤ b →
      P (4 * b + 2 - c) (2 * b + 1))
    (hevenNear : ∀ b, 2 ≤ b → ∀ m, 3 * b - 2 ≤ m → m ≤ evenNearUpper b →
      P m (2 * b))
    (hevenLeft : ∀ b, 2 ≤ b → ∀ c, 4 ≤ c → 2 * c - 5 ≤ b →
      P (4 * b - c) (2 * b))
    (hevenRight : ∀ b, 2 ≤ b → ∀ c, c ≤ 2 → 4 - c ≤ b →
      P (4 * b - c) (2 * b))
    (hevenBoundary : ∀ b, 2 ≤ b → P (5 * b - 3) (2 * b))
    (hupper : ∀ h, 3 ≤ h → ∀ m, (5 * h) / 2 - 2 ≤ m → P m h)
    (m h : Int) (hA : Admissible m h) : P m h := by
  have hh : 3 ≤ h := hA.1
  have hlower := hA.2.1
  have hcollision := hA.2.2
  let b := h / 2
  by_cases heven : h % 2 = 0
  · have hb : 2 ≤ b := by dsimp [b]; omega
    have hhform : h = 2 * b := by dsimp [b]; omega
    have hm : 3 * b - 2 ≤ m := by omega
    have hne : m ≠ 4 * b - 3 := by omega
    rw [hhform]
    rcases even_band_coverage b m hb hm hne with hn | hl | hr | hbd | hu
    · exact hevenNear b hb m hn.1 hn.2
    · have hc := (even_left_parameter_iff b m).mp hl
      have hp := hevenLeft b hb (4 * b - m) hc.1 hc.2
      simpa only [show 4 * b - (4 * b - m) = m by omega] using hp
    · have hc := (even_right_parameter_iff b m).mp hr
      have hp := hevenRight b hb (4 * b - m) hc.1 hc.2
      simpa only [show 4 * b - (4 * b - m) = m by omega] using hp
    · rw [hbd]
      exact hevenBoundary b hb
    · exact hupper (2 * b) (by omega) m (by omega)
  · have hodd : h % 2 = 1 := by omega
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hhform : h = 2 * b + 1 := by dsimp [b]; omega
    have hm : 3 * b - 1 ≤ m := by omega
    have hne : m ≠ 4 * b - 1 := by omega
    rw [hhform]
    rcases odd_band_coverage b m hb hm hne with hs | hn | hl | hr | hu
    · simpa only [hs.1, hs.2] using hthree
    · exact hoddNear b hn.1 m hn.2.1 hn.2.2
    · have hc := (odd_left_parameter_iff b m hl.1).mp hl.2
      have hp := hoddLeft b hl.1 (4 * b + 2 - m) hc.1 hc.2.1 hc.2.2
      simpa only [show 4 * b + 2 - (4 * b + 2 - m) = m by omega] using hp
    · have hc := (odd_right_parameter_iff b m).mp hr
      have hp := hoddRight b hb (4 * b + 2 - m) hc.1 hc.2
      simpa only [show 4 * b + 2 - (4 * b + 2 - m) = m by omega] using hp
    · exact hupper (2 * b + 1) (by omega) m (by omega)

/-! ## Legality and well-founded descent of the ordinary B/O recursions -/

theorem balanced_prefix_parameters (n s : Nat) (_hn : 0 < n) (_hs : s < n)
    (hprefix : 2 * s + 2 ≤ n) :
    0 < n - s - 1 ∧ s < n - s - 1 ∧ n - s - 1 < n ∧
      (n - s - 1) + s < n + s := by
  omega

theorem balanced_reflect_parameters (n s : Nat) (_hn : 0 < n) (hs : s < n)
    (hreflect : n ≤ 2 * s) :
    n - 1 - s < n ∧ n - 1 - s < s ∧
      2 * (n - 1 - s) + 2 ≤ n ∧ n + (n - 1 - s) < n + s := by
  omega

/-- Four list-construction rules suffice for the complete B domain.  The proof
uses the strictly decreasing natural-number measure n+s, including reflections. -/
theorem balanced_of_recursive_rules (B : Nat → Nat → Prop)
    (hzero : ∀ n, 0 < n → B n 0)
    (hcritical : ∀ s, 0 < s → B (2 * s + 1) s)
    (hprefix : ∀ n s, 0 < n → s < n → 2 * s + 2 ≤ n →
      B (n - s - 1) s → B n s)
    (hreflect : ∀ n s, 0 < n → s < n → n ≤ 2 * s →
      B n (n - 1 - s) → B n s)
    (n s : Nat) (hn : 0 < n) (hs : s < n) : B n s := by
  have hrec : ∀ μ n s : Nat, n + s = μ → 0 < n → s < n → B n s := by
    intro μ
    induction μ using Nat.strongRecOn with
    | ind μ ih =>
      intro n s hμ hn hs
      by_cases hs₀ : s = 0
      · subst s
        exact hzero n hn
      · by_cases hc : n = 2 * s + 1
        · rw [hc]
          exact hcritical s (by omega)
        · by_cases hp : 2 * s + 2 ≤ n
          · have hparams := balanced_prefix_parameters n s hn hs hp
            apply hprefix n s hn hs hp
            exact ih ((n - s - 1) + s) (by omega) (n - s - 1) s rfl
              hparams.1 hparams.2.1
          · have hr : n ≤ 2 * s := by omega
            have hparams := balanced_reflect_parameters n s hn hs hr
            apply hreflect n s hn hs hr
            exact ih (n + (n - 1 - s)) (by omega) n (n - 1 - s) rfl hn hparams.1
  exact hrec (n + s) n s rfl hn hs

theorem odd_reflect_parameters (n u : Nat) (hu : u ≤ n) (hreflect : n < 2 * u) :
    n - u ≤ n ∧ 2 * (n - u) ≠ n ∧ 2 * (n - u) < n ∧
      n + (n - u) < n + u := by
  omega

theorem odd_one_extension_parameters (n : Nat) (hn : 5 ≤ n) :
    2 ≤ n - 3 ∧ n - 3 - 1 - 1 < n - 3 ∧ 3 + 1 < n + 1 := by
  omega

theorem odd_general_parameters (n u : Nat) (hu : 2 ≤ u) (hn : 2 * u + 2 ≤ n) :
    0 < u + 1 ∧ 1 ≤ u + 1 ∧ 2 * 1 ≠ u + 1 ∧
      (u + 1) + 1 < n + u ∧ u + 1 ≤ n - (u + 1) ∧
      n - (u + 1) - u - 1 < n - (u + 1) := by
  omega

theorem odd_extension_parameters (n₀ u t : Nat) (hu : u ≤ n₀) (ht : u + 1 ≤ t) :
    0 < t ∧ t - u - 1 < t ∧ 2 * u < n₀ + t := by
  omega

/-- All recursion in O reduces the measure n+u.  The isolated O(4,1) seed is
retained explicitly rather than being hidden in a recursive rule. -/
theorem odd_of_recursive_rules (O : Nat → Nat → Prop)
    (hzero : ∀ n, 0 < n → O n 0)
    (hcritical : ∀ u, 0 < u → O (2 * u + 1) u)
    (hfour : O 4 1)
    (hone : ∀ n, 5 ≤ n → O 3 1 → O n 1)
    (hgeneral : ∀ n u, 2 ≤ u → 2 * u + 2 ≤ n → O (u + 1) 1 → O n u)
    (hreflect : ∀ n u, 0 < n → u ≤ n → n < 2 * u → O n (n - u) → O n u)
    (n u : Nat) (hn : 0 < n) (hu : u ≤ n) (hne : 2 * u ≠ n) : O n u := by
  have hrec : ∀ μ n u : Nat,
      n + u = μ → 0 < n → u ≤ n → 2 * u ≠ n → O n u := by
    intro μ
    induction μ using Nat.strongRecOn with
    | ind μ ih =>
      intro n u hμ hn hu hne
      by_cases hr : n < 2 * u
      · have hparams := odd_reflect_parameters n u hu hr
        apply hreflect n u hn hu hr
        exact ih (n + (n - u)) (by omega) n (n - u) rfl hn hparams.1 hparams.2.1
      · by_cases hu₀ : u = 0
        · subst u
          exact hzero n hn
        · by_cases hc : n = 2 * u + 1
          · rw [hc]
            exact hcritical u (by omega)
          · have hext : 2 * u + 2 ≤ n := by omega
            by_cases hu₁ : u = 1
            · subst u
              by_cases hn₄ : n = 4
              · subst n
                exact hfour
              · exact hone n (by omega) (hcritical 1 (by decide))
            · have hu₂ : 2 ≤ u := by omega
              have hparams := odd_general_parameters n u hu₂ hext
              apply hgeneral n u hu₂ hext
              exact ih ((u + 1) + 1) (by omega) (u + 1) 1 rfl
                hparams.1 hparams.2.1 hparams.2.2.1
  exact hrec (n + u) n u rfl hn hu hne

/-! ## Parameter cases of the oriented balanced-path helper -/

theorem backward_balanced_cases (n s : Nat) (hs : 2 ≤ s) (hn : 2 * s ≤ n)
    (hexc : ¬ (n = 4 ∧ s = 2)) :
    (n = 2 * s ∧ 3 ≤ s) ∨ n = 2 * s + 1 ∨ n = 2 * s + 2 ∨
      (s = 2 ∧ n = 7) ∨ (s = 2 ∧ 8 ≤ n) ∨ (3 ≤ s ∧ 2 * s + 3 ≤ n) := by
  omega

theorem central_backward_source_parameters (s : Nat) (hs : 2 ≤ s) (hexc : s ≠ 3) :
    s + 1 = 3 ∨ 5 ≤ s + 1 := by
  omega

theorem backward_general_parameters (n s : Nat) (hs : 3 ≤ s) (hn : 2 * s + 3 ≤ n) :
    5 ≤ s + 2 ∧ 0 < n - (s + 2) ∧ s < n - (s + 2) ∧
      (s + 2) - 1 - 1 < s + 2 := by
  omega

theorem backward_anchor_two_parameters (n : Nat) (hn : 8 ≤ n) :
    0 < n - 5 ∧ 2 < n - 5 ∧ 2 < 5 := by
  omega

end Spider.HoleArithmetic
