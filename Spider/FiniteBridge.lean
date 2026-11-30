import Spider.BridgeCertificates

namespace Spider.BridgeData

theorem maximum_of_key {k l e : Nat} (hk : 2≤k)
    (hkey : (l,e)∈expectedKeys) : MaximumAt k l e := by
  rw [←exact_keys] at hkey
  obtain ⟨c,hmem,hce⟩ := List.mem_map.mp hkey
  have hl : c.val.length=l := congrArg Prod.fst hce
  have he : c.val.edge=e := congrArg Prod.snd hce
  have hv := c.property
  have hp : 0<l := by have := hv.1; omega
  have hep : e<2*l := by have := hv.2.2.1; omega
  obtain ⟨xs,cut,hg,hα,hc,hm⟩ := Certificate.valid_alpha_maximum hv
  rw [hl] at hg hα hm
  rw [he] at hm
  exact alpha_seed_to_any_legs hk hp hg hα hc hep hm

theorem maximum39 {k e : Nat} (hk : 2≤k) (he₀ : 74≤e) (he₁ : e≤78) :
    MaximumAt k 79 e := by
  by_cases hlast : e=78
  · subst e
    exact Leaf.leaf_maximumAt k 79 (by omega) (by decide)
  · apply maximum_of_key hk
    unfold expectedKeys
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨e,List.mem_range'.mpr ⟨e-72,by omega,by omega⟩,rfl⟩

theorem maximum48_52 {k m e : Nat} (hk : 2≤k) (hm₀ : 48≤m) (hm₁ : m≤52)
    (he₀ : 12*(m/7)-8≤e) (he₁ : e<2*m-6) : MaximumAt k (2*m+1) e := by
  apply maximum_of_key hk
  unfold expectedKeys
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨m,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · apply List.mem_map.mpr
    refine ⟨e,List.mem_range'.mpr ⟨e-(12*(m/7)-8),by omega,by omega⟩,rfl⟩

end Spider.BridgeData
