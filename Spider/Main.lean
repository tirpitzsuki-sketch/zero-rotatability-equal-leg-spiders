import Spider.Assembly
import Spider.HoleComplete

namespace Spider

/-- Every equal-leg spider with positive leg count and positive leg length
has a graceful labeling placing zero at any prescribed vertex. -/
theorem equalLegConjecture : EqualLegConjecture :=
  equalLegConjecture_of_holes Paths.hasHole_complete

theorem equal_leg_zero_rotatable (k l : Nat) (hk : 0<k) (hl : 0<l) :
    ZeroRotatable k l := equalLegConjecture k l hk hl

theorem equal_leg_prescribed_zero (k l v : Nat) (hk : 0<k) (hl : 0<l)
    (hv : v≤k*l) : ∃ labels, Graceful k l labels ∧ labels.getD v 0=0 :=
  equal_leg_zero_rotatable k l hk hl v hv

theorem large_odd_strong {k l : Nat} (hk : 2≤k) (hl : 79≤l) (ho : l%2=1) :
    StronglyGraceful k l := large_odd_strong_of_holes Paths.hasHole_complete hk hl ho

end Spider
