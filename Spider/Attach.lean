import Spider.Central
import Spider.Extension

namespace Spider

theorem exists_central_tail (k l : Nat) (hl : 0 < l) :
    ∃ extra : List Nat, Graceful k l (0::extra) := by
  have hg := Central.central_graceful k l hl
  have hz := Central.central_zero k l
  cases heq : Central.labels k l with
  | nil =>
    have hlen := graceful_length hg
    rw [heq] at hlen
    simp at hlen
  | cons x xs =>
    have hx : x=0 := by simpa [heq] using hz
    exact ⟨xs, by simpa [heq, hx] using hg⟩

theorem alpha_seed_to_any_legs {k l e cut : Nat} {seed : List Nat}
    (hk : 2 ≤ k) (hl : 0 < l) (hs : Graceful 2 l seed)
    (ha : Alpha 2 l cut seed) (hb : BoundaryCenter cut seed)
    (he : e < 2*l) (hm : edgeDiff l seed e = 2*l) : MaximumAt k l e := by
  obtain ⟨extra, hg⟩ := exists_central_tail (k-2) l hl
  have h := Extension.alpha_attachment_maximum hs ha hb hg he hm
  have hk' : 2+(k-2)=k := by omega
  simpa only [hk'] using h

end Spider
