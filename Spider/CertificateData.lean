import Spider.CertificateData003
import Spider.CertificateData005
import Spider.CertificateData007
import Spider.CertificateData009
import Spider.CertificateData011
import Spider.CertificateData013
import Spider.CertificateData015
import Spider.CertificateData017
import Spider.CertificateData019
import Spider.CertificateData023
import Spider.CertificateData025
import Spider.CertificateData029
import Spider.CertificateData031
import Spider.CertificateData035
import Spider.CertificateData037
import Spider.CertificateData041
import Spider.CertificateData043
import Spider.CertificateData047
import Spider.CertificateData049
import Spider.CertificateData051
import Spider.CertificateData053
import Spider.CertificateData055
import Spider.CertificateData057
import Spider.CertificateData059
import Spider.CertificateData061
import Spider.CertificateData063
import Spider.CertificateData065
import Spider.CertificateData067
import Spider.CertificateData069
import Spider.CertificateData071
import Spider.CertificateData073
import Spider.CertificateData077

/-! All 1216 fixed interior-edge witnesses and exact finite coverage. -/

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Spider.CertificateData

def strongLengths : List Nat :=
  [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 77]

def all : List CheckedCertificate :=
  data003 ++
  data005 ++
  data007 ++
  data009 ++
  data011 ++
  data013 ++
  data015 ++
  data017 ++
  data019 ++
  data023 ++
  data025 ++
  data029 ++
  data031 ++
  data035 ++
  data037 ++
  data041 ++
  data043 ++
  data047 ++
  data049 ++
  data051 ++
  data053 ++
  data055 ++
  data057 ++
  data059 ++
  data061 ++
  data063 ++
  data065 ++
  data067 ++
  data069 ++
  data071 ++
  data073 ++
  data077

def expectedKeys : List (Nat × Nat) :=
  strongLengths.flatMap fun l => (List.range (l - 2)).map fun i => (l, i + 1)

theorem count : all.length = 1216 := by decide +kernel

/-- Equality proves both exact order and multiplicity of the covered keys. -/
theorem exact_key_coverage :
    all.map (fun c => c.val.key) = expectedKeys := by decide +kernel

theorem expectedKeys_nodup : expectedKeys.Nodup := by
  unfold expectedKeys
  apply List.pairwise_flatMap.mpr
  constructor
  · intro l _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {a b} hne heq => hne (by
      have h := congrArg Prod.snd heq
      omega)) List.nodup_range
  · exact List.Pairwise.imp (fun {a b} hne => by
      intro x hx y hy heq
      obtain ⟨i, _, hix⟩ := List.mem_map.mp hx
      obtain ⟨j, _, hjy⟩ := List.mem_map.mp hy
      have hxy : (a, i+1)=(b, j+1) := hix.trans (heq.trans hjy.symm)
      exact hne (congrArg Prod.fst hxy)) (by decide : strongLengths.Nodup)

theorem no_duplicate_keys : (all.map (fun c => c.val.key)).Nodup := by
  rw [exact_key_coverage]
  exact expectedKeys_nodup

theorem exists_valid_of_mem_key {l e : Nat}
    (h : (l, e) ∈ all.map (fun c => c.val.key)) :
    ∃ c : Certificate, c.length = l ∧ c.edge = e ∧ c.Valid := by
  obtain ⟨c, _, hk⟩ := List.mem_map.mp h
  have hlen : c.val.length = l := congrArg Prod.fst hk
  have hedge : c.val.edge = e := congrArg Prod.snd hk
  exact ⟨c.val, hlen, hedge, c.property⟩

/-- Finite coverage expressed without referring to implementation lists. -/
theorem interior_witness {l e : Nat} (hl : l ∈ strongLengths)
    (he : 1 ≤ e) (hi : e + 1 < l) :
    ∃ c : Certificate, c.length = l ∧ c.edge = e ∧ c.Valid := by
  apply exists_valid_of_mem_key
  rw [exact_key_coverage]
  apply List.mem_flatMap.mpr
  refine ⟨l, hl, ?_⟩
  apply List.mem_map.mpr
  refine ⟨e - 1, ?_, ?_⟩
  · apply List.mem_range.mpr
    omega
  · simp only [Prod.mk.injEq, true_and]
    omega

theorem interior_maximumAt {l e : Nat} (hl : l ∈ strongLengths)
    (he : 1 ≤ e) (hi : e + 1 < l) : MaximumAt 2 l e := by
  obtain ⟨c, hlen, hedge, hv⟩ := interior_witness hl he hi
  have h := Certificate.valid_maximumAt hv
  simpa only [hlen, hedge] using h

theorem interior_alpha_maximum {l e : Nat} (hl : l ∈ strongLengths)
    (he : 1 ≤ e) (hi : e + 1 < l) :
    ∃ labels : List Nat, ∃ cut : Nat,
      Graceful 2 l labels ∧ Alpha 2 l cut labels ∧
      BoundaryCenter cut labels ∧ edgeDiff l labels e = 2 * l := by
  obtain ⟨c, hlen, hedge, hv⟩ := interior_witness hl he hi
  have h := Certificate.valid_alpha_maximum hv
  simpa only [hlen, hedge] using h

end Spider.CertificateData
