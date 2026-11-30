import Spider.FixedTail
import Spider.NearLeafMultiple
import Spider.LargeOdd
import Spider.Leaf

namespace Spider

theorem fixed_tail_of_holes (hP : LargeOdd.FullHole) : LargeOdd.FixedTail := by
  intro m k e hm hk he₀ he₁
  by_cases hlast : e=2*m
  · subst e
    simpa using Leaf.leaf_maximumAt k (2*m+1) (by omega) (by omega)
  let a := m/5
  let d := 2*m+1-e
  have ha : 8≤a := by dsimp [a]; omega
  have hma : 5*a≤m ∧ m<5*a+5 := by dsimp [a]; omega
  have hd₀ : 2≤d := by dsimp [d]; omega
  have hd₁ : d≤7 := by dsimp [d]; omega
  have hbase : Paths.HasBalancedMaximum (3*a) a (6*a-d-1) := by
    by_cases hd : d=2
    · have h := Paths.NearLeafMultiple.maximum a (by omega)
      have hi : 6*a-d-1=6*a-3 := by omega
      simpa only [hi] using h
    · exact Paths.FixedTail.source_maximum a d ha (by omega) hd₁
  have hext := Paths.prependMaximum (t := m-3*a) (by omega) (by omega) (by omega) hbase
  have hs : 3*a+(m-3*a)=m := by omega
  have hanchor : a+(m-3*a)=m-2*a := by omega
  have hidx : 6*a-d-1+2*(m-3*a)=e-2 := by dsimp [d]; omega
  rw [hs,hanchor,hidx] at hext
  have hhole : Paths.HasHole m ((m-2*a)+3) := hP _ _ (by omega) (by omega) (by omega)
  have hresult := Paths.D7.transferMaximum (by omega : m-2*a<m) hext hhole hk
  have heq : e-2+2=e := by omega
  simpa only [heq] using hresult

end Spider
