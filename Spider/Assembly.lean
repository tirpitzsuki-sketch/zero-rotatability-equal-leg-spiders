import Spider.Terminal
import Spider.FiniteBridge
import Spider.BaseFamilies
import Spider.PathZero

namespace Spider

theorem finite_bridge : LargeOdd.FiniteBridge := by
  intro m k e hk hcase
  rcases hcase with ⟨rfl,he₀,he₁⟩ | ⟨hm₀,hm₁,he₀,he₁⟩
  · exact BridgeData.maximum39 hk he₀ he₁
  · exact BridgeData.maximum48_52 hk hm₀ hm₁ he₀ he₁

theorem large_odd_strong_of_holes (hP : LargeOdd.FullHole) {k a : Nat}
    (hk : 2≤k) (ha : 79≤a) (hodd : a%2=1) : StronglyGraceful k a := by
  obtain ⟨m,hm,heq⟩ := Coverage.large_odd_length_parameter a ha hodd
  rw [heq]
  exact LargeOdd.strong hP (fixed_tail_of_holes hP) finite_bridge hm hk

/-- All construction interfaces except the independently defined hole-path
classification have already been discharged here. -/
theorem equalLegConjecture_of_holes (hP : LargeOdd.FullHole) : EqualLegConjecture := by
  intro k l hk hl
  apply Coverage.all_parameters_of_construction_hypotheses StronglyGraceful ZeroRotatable
  · exact Paths.path_zero_rotatable
  · intro k hk a ha hodd hcase
    rcases hcase with hlarge | hsmall
    · exact large_odd_strong_of_holes hP hk hlarge hodd
    · exact small_core_strong hk hsmall
  · intro k hk n hn hs
    exact Subdivision.strong_double hn hs
  · intro k hk n hn hs
    exact strong_implies_zero (by omega) hn hs
  · intro k hk n hn hs
    exact Subdivision.strong_triple (by omega) hn hs
  · exact hk
  · exact hl

end Spider
