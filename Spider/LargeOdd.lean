import Spider.OddPrefix
import Spider.TailFamilies
import Spider.FirstEdge
import Spider.Arms

/-! # Assembly of the infinite odd-length construction

Every variable prefix and tail interval used here is already an actual path
and spider construction. The remaining full hole-path domain, seven fixed
terminal positions, and 107 explicitly located finite bridge positions are
exposed as hypotheses, rather than being declared as unproved facts.
-/

namespace Spider.LargeOdd

open Paths

/-- The exact full domain of the source's missing-label path theorem. -/
def FullHole : Prop := ∀ m h : Nat,
  3 ≤ h → 3*h/2-2 ≤ m → m ≠ 2*h-3 → HasHole m h

/-- The seven fixed terminal edges used after the variable tail. -/
def FixedTail : Prop := ∀ m k e : Nat,
  40 ≤ m → 2 ≤ k → 2*m-6 ≤ e → e ≤ 2*m → MaximumAt k (2*m+1) e

/-- Exactly five terminal positions at M=39, and 102 gaps between the old
prefix and fixed tail at 48≤M≤52. -/
def FiniteBridge : Prop := ∀ m k e : Nat, 2 ≤ k →
  ((m=39 ∧ 2*m-4 ≤ e ∧ e ≤ 2*m) ∨
    (48 ≤ m ∧ m ≤ 52 ∧ 12*(m/7)-8 ≤ e ∧ e < 2*m-6)) →
  MaximumAt k (2*m+1) e

theorem hole_of_linear (hP : FullHole) {m h : Nat} (hh : 3 ≤ h)
    (hm : 3*h ≤ 2*m+5) (hne : m ≠ 2*h-3) : HasHole m h :=
  hP m h hh (by omega) hne

theorem first_four (hP : FullHole) {m k e : Nat} (hm : 14 ≤ m)
    (hk : 2 ≤ k) (he : e < 4) : MaximumAt k (2*m+1) e := by
  have hc : e=0 ∨ e=1 ∨ e=2 ∨ e=3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact Central.central_maximumAt k (2*m+1) (by omega) (by omega)
  · exact FirstEdge.maximum k m hk (by omega)
  · exact D7.smallSecondMaximum (by omega) hk (hP m 3 (by omega) (by omega) (by omega))
  · exact D7.smallThirdMaximum (by omega) hk (hP m 4 (by omega) (by omega) (by omega))

theorem six_prefix (hP : FullHole) {m k e : Nat} (hm : 14 ≤ m)
    (hk : 2 ≤ k) (he : e < 12*(m/7)-8) : MaximumAt k (2*m+1) e := by
  by_cases hs : e < 4
  · exact first_four hP hm hk hs
  · exact D7.sixMaximum hm hk (by omega) he (hP m 8 (by omega) (by omega) (by omega))

theorem large_prefix (hP : FullHole) {m k e : Nat} (hm : 53 ≤ m)
    (hk : 2 ≤ k) (he : e < 2*m-2*D7.rounds m) : MaximumAt k (2*m+1) e := by
  have hc := D7.twentyOne_conditions hm
  exact D7.prefixMaximum hm hk (fun i hi => first_four hP (by omega) hk hi)
    (hP m 8 (by omega) (by omega) (by omega))
    (hole_of_linear hP hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2) he

theorem even_tail (hP : FullHole) {m k v offset : Nat} (hk : 2 ≤ k)
    (hv : 2 ≤ v) (ho : offset < 4) (hbound : 10*v+24 ≤ m)
    (hparity : (m-2*v)%4=0) :
    MaximumAt k (2*m+1) (2*m-2*v-1-offset) := by
  let c := (m-2*v)/4
  have hsize : 4*c+2*v=m := by dsimp [c]; omega
  have hc : 2*v+6 ≤ c := by dsimp [c]; omega
  have hB := even_tail_balanced c v offset hv ho hc
  have hhole : HasHole (4*c+2*v) ((2*c+v-1)+3) :=
    hP _ _ (by omega) (by omega) (by omega)
  have hz := D7.transferMaximum (by omega : 2*c+v-1 < 4*c+2*v) hB hhole hk
  have hidx : 2*(4*c+2*v)-(2*v+offset)-3+2 = 2*m-2*v-1-offset := by omega
  rw [hidx, hsize] at hz
  exact hz

theorem odd_tail (hP : FullHole) {m k v offset : Nat} (hk : 2 ≤ k)
    (hv : 2 ≤ v) (ho : offset < 4) (hbound : 6*v+23 ≤ m)
    (hparity : (m-2*v-3)%4=0) :
    MaximumAt k (2*m+1) (2*m-2*v-offset) := by
  let c := (m-2*v-3)/4
  have hsize : 4*c+2*v+3=m := by dsimp [c]; omega
  have hc : v+5 ≤ c := by dsimp [c]; omega
  have hB := odd_tail_balanced c v offset hv ho hc
  have hhole : HasHole (4*c+2*v+3) ((2*c+v+1)+3) :=
    hP _ _ (by omega) (by omega) (by omega)
  have hz := D7.transferMaximum (by omega : 2*c+v+1 < 4*c+2*v+3) hB hhole hk
  have hidx : 2*(4*c+2*v+3)-(2*v+offset)-2+2 = 2*m-2*v-offset := by omega
  rw [hidx, hsize] at hz
  exact hz

/-- The floor construction uses only natural numbers; the parity residue is
written as a sum so that no truncated subtraction can change it. -/
theorem four_block (A V e : Nat) (hA : 6 ≤ A)
    (he₀ : A-2*V-3 ≤ e) (he₁ : e ≤ A-6) :
    ∃ v offset, 2 ≤ v ∧ v ≤ V ∧ (v+V)%2=0 ∧ offset < 4 ∧
      e=A-2*v-offset := by
  let v := (A-e)/2-(((A-e)/2+V)%2)
  refine ⟨v, A-e-2*v, ?_⟩
  dsimp [v]
  omega

theorem large_radial (hP : FullHole) (hT : FixedTail) {m k e : Nat}
    (hm : 53 ≤ m) (hk : 2 ≤ k) (he : e < 2*m+1) : MaximumAt k (2*m+1) e := by
  by_cases hpre : e < 2*m-2*D7.rounds m
  · exact large_prefix hP hm hk hpre
  · by_cases hend : 2*m-6 ≤ e
    · exact hT m k e (by omega) hk hend (by omega)
    · by_cases heven : m%2=0
      · let A := (m-24)/10
        let V := A-((A+m/2)%2)
        have hv : 2 ≤ V ∧ 10*V+24 ≤ m ∧ m < 10*V+44 ∧ (m-2*V)%4=0 := by
          dsimp [V, A]
          omega
        have hstart : (2*m-1)-2*V-3 ≤ e := by
          dsimp [D7.rounds] at hpre
          omega
        obtain ⟨v, offset, hv₀, hv₁, hp, ho, heq⟩ :=
          four_block (2*m-1) V e (by omega) hstart (by omega)
        have hb : 10*v+24 ≤ m := by omega
        have hpar : (m-2*v)%4=0 := by omega
        have hz := even_tail hP hk hv₀ ho hb hpar
        have hi : 2*m-2*v-1-offset=e := by omega
        simpa only [hi] using hz
      · have hodd : m%2=1 := by omega
        let A := (m-23)/6
        let V := A-((A+(m-3)/2)%2)
        have hv : 2 ≤ V ∧ 6*V+23 ≤ m ∧ m < 6*V+35 ∧ (m-2*V-3)%4=0 := by
          dsimp [V, A]
          omega
        have hstart : (2*m)-2*V-3 ≤ e := by
          dsimp [D7.rounds] at hpre
          omega
        obtain ⟨v, offset, hv₀, hv₁, hp, ho, heq⟩ :=
          four_block (2*m) V e (by omega) hstart (by omega)
        have hb : 6*v+23 ≤ m := by omega
        have hpar : (m-2*v-3)%4=0 := by omega
        have hz := odd_tail hP hk hv₀ ho hb hpar
        have hi : 2*m-2*v-offset=e := by omega
        simpa only [hi] using hz

theorem bridge_radial (hP : FullHole) (hT : FixedTail) (hF : FiniteBridge)
    {m k e : Nat} (hm₀ : 39 ≤ m) (hm₁ : m ≤ 52) (hk : 2 ≤ k)
    (he : e < 2*m+1) : MaximumAt k (2*m+1) e := by
  by_cases ho : e < 12*(m/7)-8
  · exact six_prefix hP (by omega) hk ho
  · by_cases hm : m ≤ 47
    · by_cases ht : 2*m-4 ≤ e
      · by_cases hm39 : m=39
        · exact hF m k e hk (Or.inl ⟨hm39, ht, by omega⟩)
        · exact hT m k e (by omega) hk (by omega) (by omega)
      · have hlegal : 14*2+11 ≤ m := by omega
        have hlow : 2*m-12-14*2 ≤ e := by omega
        exact D7.prependIntervalMaximum (r := 2) hlegal hk hlow (by omega)
          (hP m (m-7*2) (by omega) (by omega) (by omega))
    · by_cases ht : 2*m-6 ≤ e
      · exact hT m k e (by omega) hk ht (by omega)
      · exact hF m k e hk (Or.inr ⟨by omega, hm₁, by omega, by omega⟩)

theorem all_radial (hP : FullHole) (hT : FixedTail) (hF : FiniteBridge)
    {m k e : Nat} (hm : 39 ≤ m) (hk : 2 ≤ k) (he : e < 2*m+1) :
    MaximumAt k (2*m+1) e := by
  by_cases hlarge : 53 ≤ m
  · exact large_radial hP hT hlarge hk he
  · exact bridge_radial hP hT hF hm (by omega) hk he

theorem strong (hP : FullHole) (hT : FixedTail) (hF : FiniteBridge)
    {m k : Nat} (hm : 39 ≤ m) (hk : 2 ≤ k) : StronglyGraceful k (2*m+1) := by
  apply Arms.radial_implies_strong (by omega) (by omega)
  exact fun e he => all_radial hP hT hF hm hk he

end Spider.LargeOdd
