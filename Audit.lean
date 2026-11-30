import Spider

/-! The final theorem below has no hole-path, prefix, tail, or certificate
existence arguments. Its only parameters are positive integers and the
specified vertex of the numbered equal-leg spider. -/

#check Spider.equalLegConjecture
#check Spider.equal_leg_zero_rotatable
#check Spider.equal_leg_prescribed_zero
#check Spider.large_odd_strong
#check Spider.Paths.hasHole_complete

#print axioms Spider.equalLegConjecture
#print axioms Spider.equal_leg_prescribed_zero
#print axioms Spider.large_odd_strong
#print axioms Spider.Paths.hasHole_complete
#print axioms Spider.CertificateData.exact_key_coverage
#print axioms Spider.BridgeData.exact_keys

example (k l v : Nat) (hk : 0<k) (hl : 0<l) (hv : v≤k*l) :
    ∃ labels, Spider.Graceful k l labels ∧ labels.getD v 0=0 :=
  Spider.equal_leg_prescribed_zero k l v hk hl hv
