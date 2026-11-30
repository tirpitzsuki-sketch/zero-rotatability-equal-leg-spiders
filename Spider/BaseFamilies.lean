import Spider.CertificateData
import Spider.Attach
import Spider.Arms
import Spider.Leaf
import Spider.Subdivision
import Spider.TripleSubdivision
import Spider.Coverage

namespace Spider

theorem strong_core_positive {a : Nat} (ha : a ∈ CertificateData.strongLengths) :
    0 < a := by
  simp only [CertificateData.strongLengths, List.mem_cons, List.not_mem_nil, or_false] at ha
  omega

/-- An unconditional theorem: all 33 certified odd cores, with arbitrarily
many legs, have the stronger prescribed-maximum-edge property. -/
theorem small_core_strong {k l : Nat} (hk : 2 ≤ k)
    (hl : l ∈ CertificateData.strongLengths) : StronglyGraceful k l := by
  have hlpos := strong_core_positive hl
  have hkpos : 0 < k := by omega
  apply Arms.radial_implies_strong hkpos hlpos
  intro e he
  by_cases hz : e=0
  · simpa [hz] using Central.central_maximumAt k l hkpos hlpos
  · by_cases heLast : e+1=l
    · have heq : e=l-1 := by omega
      simpa [heq] using Leaf.leaf_maximumAt k l hkpos hlpos
    · obtain ⟨xs, c, hg, ha, hb, hm⟩ :=
        CertificateData.interior_alpha_maximum (e := e) hl (by omega) (by omega)
      exact alpha_seed_to_any_legs (e := e) hk hlpos hg ha hb (by omega) hm

theorem small_core_zero {k l : Nat} (hk : 2 ≤ k)
    (hl : l ∈ CertificateData.strongLengths) : ZeroRotatable k l :=
  strong_implies_zero (by omega) (strong_core_positive hl) (small_core_strong hk hl)

/-- Infinitely many lengths, not a finite computation: double any fixed
certified odd core an arbitrary number of times. -/
theorem dyadic_core_strong {k a : Nat} (hk : 2 ≤ k)
    (ha : a ∈ CertificateData.strongLengths) (r : Nat) :
    StronglyGraceful k (2^r*a) := by
  induction r with
  | zero => simpa using small_core_strong hk ha
  | succ r ih =>
    have hp : 0 < 2^r*a := Nat.mul_pos (Nat.pow_pos (by decide)) (strong_core_positive ha)
    have hd := Subdivision.strong_double hp ih
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hd

theorem dyadic_core_zero {k a : Nat} (hk : 2 ≤ k)
    (ha : a ∈ CertificateData.strongLengths) (r : Nat) :
    ZeroRotatable k (2^r*a) := by
  exact strong_implies_zero (by omega)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (strong_core_positive ha))
    (dyadic_core_strong hk ha r)

/-- Tripling is applied after all doublings, so its weaker zero-rotatability
conclusion is never used as an input to the stronger doubling theorem. -/
theorem tripled_dyadic_core_zero {k a : Nat} (hk : 2≤k)
    (ha : a∈CertificateData.strongLengths) (r : Nat) :
    ZeroRotatable k (2^r*(3*a)) := by
  have h := Subdivision.strong_triple (by omega : 0<k)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (strong_core_positive ha))
    (dyadic_core_strong hk ha r)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

theorem strongCores_eq_certified : Coverage.strongCores=CertificateData.strongLengths := rfl

/-- Every positive odd core below 79 is covered, and can be multiplied by any
power of two.  The six triple cores use a final tripling. -/
theorem small_odd_core_zero {k a : Nat} (hk : 2≤k)
    (ha : 0<a) (hodd : a%2=1) (hsmall : a<79) (r : Nat) :
    ZeroRotatable k (2^r*a) := by
  rcases Coverage.odd_core_classification a ha hodd with hlarge | hstrong | htriple
  · omega
  · exact dyadic_core_zero hk hstrong r
  · obtain ⟨b,hb,hab⟩ := Coverage.triple_core_source a htriple
    rw [hab]
    exact tripled_dyadic_core_zero hk hb r

end Spider
