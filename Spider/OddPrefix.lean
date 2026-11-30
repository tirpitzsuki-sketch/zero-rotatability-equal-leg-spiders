import Spider.BalancedOps
import Spider.Transfer
import Spider.Coverage

/-! # D7 and the complete odd-length maximum-edge prefixes -/

namespace Spider.Paths.D7

def gadget (n : Nat) (forward : Bool) (i : Nat) : Nat :=
  let z := 2*n+6
  if forward then [7,z+1,6,z+2,4,z+3,2,z+4,1,z+6,0,z+7,3,z].getD i 0
  else [z,6,z+1,4,z+2,3,z+4,2,z+6,1,z+7,0,z+3,7].getD i 0

def extraCode (forward : Bool) (i : Nat) : Nat :=
  if forward then [5,11,7,6,8,4,9,2,10,1,12,0,13,3].getD i 0
  else [5,11,6,7,4,8,3,10,2,12,1,13,0,9].getD i 0

def deltaOffset (forward : Bool) (i : Nat) : Nat :=
  if forward then [0,1,2,4,5,7,8,9,11,12,13,10,3].getD i 0
  else [0,1,3,4,5,7,8,10,11,12,13,9,2].getD i 0

def outerCode (forward : Bool) (i : Nat) : Nat :=
  if i < 13 then deltaOffset forward i else 6

def extraValue (n c : Nat) : Nat := if c < 7 then c else 2*n+6+(c-6)

set_option maxRecDepth 10000 in
theorem extraCode_finite : ∀ o : Bool,
    (∀ i : Fin 14, extraCode o i.val < 14) ∧
    (∀ i j : Fin 14, extraCode o i.val = extraCode o j.val → i.val = j.val) ∧
    (∀ c : Fin 14, ∃ i : Fin 14, extraCode o i.val = c.val) := by decide

set_option maxRecDepth 10000 in
theorem outerCode_finite : ∀ o : Bool,
    (∀ i : Fin 14, outerCode o i.val < 14) ∧
    (∀ i j : Fin 14, outerCode o i.val = outerCode o j.val → i.val = j.val) ∧
    (∀ c : Fin 14, ∃ i : Fin 14, outerCode o i.val = c.val) := by decide

theorem extraCode_bound (o : Bool) {i : Nat} (hi : i < 14) : extraCode o i < 14 :=
  (extraCode_finite o).1 ⟨i, hi⟩

theorem extraCode_injective (o : Bool) {i j : Nat} (hi : i < 14) (hj : j < 14)
    (h : extraCode o i = extraCode o j) : i = j :=
  (extraCode_finite o).2.1 ⟨i, hi⟩ ⟨j, hj⟩ h

theorem extraCode_surjective (o : Bool) {c : Nat} (hc : c < 14) :
    ∃ i : Nat, i < 14 ∧ extraCode o i = c := by
  obtain ⟨i, hi⟩ := (extraCode_finite o).2.2 ⟨c, hc⟩
  exact ⟨i.val, i.isLt, hi⟩

theorem outerCode_bound (o : Bool) {i : Nat} (hi : i < 14) : outerCode o i < 14 :=
  (outerCode_finite o).1 ⟨i, hi⟩

theorem outerCode_injective (o : Bool) {i j : Nat} (hi : i < 14) (hj : j < 14)
    (h : outerCode o i = outerCode o j) : i = j :=
  (outerCode_finite o).2.1 ⟨i, hi⟩ ⟨j, hj⟩ h

theorem outerCode_surjective (o : Bool) {c : Nat} (hc : c < 14) :
    ∃ i : Nat, i < 14 ∧ outerCode o i = c := by
  obtain ⟨i, hi⟩ := (outerCode_finite o).2.2 ⟨c, hc⟩
  exact ⟨i.val, i.isLt, hi⟩

theorem extraValue_bound (n c : Nat) (hc : c < 14) : extraValue n c < 2*(n+7) := by
  dsimp [extraValue]
  split <;> omega

theorem extraValue_outside (n c : Nat) : extraValue n c < 7 ∨ 2*n+6 < extraValue n c := by
  dsimp [extraValue]
  split <;> omega

theorem extraValue_injective (n c d : Nat) (h : extraValue n c = extraValue n d) : c = d := by
  dsimp [extraValue] at h
  split at h <;> split at h <;> omega

theorem extraValue_surjective (n y : Nat) (hy : y < 2*(n+7))
    (hout : y < 7 ∨ 2*n+6 < y) : ∃ c, c < 14 ∧ extraValue n c = y := by
  rcases hout with hlo | hhi
  · exact ⟨y, by omega, by simp [extraValue, hlo]⟩
  · refine ⟨y-(2*n+6)+6, by omega, ?_⟩
    dsimp [extraValue]
    split <;> omega

theorem extraCode_first (o : Bool) : extraCode o 0 = 5 ∧ extraCode o 1 = 11 := by
  cases o <;> decide

theorem outerCode_maximum (o : Bool) : outerCode o 10 = 13 := by
  cases o <;> decide

theorem gadget_endpoints (n : Nat) (o : Bool) :
    gadget n o 0 = (if o then 7 else 2*n+6) ∧
      gadget n o 13 = (if o then 2*n+6 else 7) := by
  cases o <;> simp [gadget]

theorem gadget_extra (n : Nat) (o : Bool) (s : Nat) (hs₀ : 1 ≤ s) (hs₁ : s ≤ 12) :
    extraValue n (extraCode o (s+1)) = gadget n o s := by
  have hs : s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 := by omega
  cases o <;> rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs <;>
    subst s <;> simp [extraValue, extraCode, gadget] <;> omega

theorem gadget_delta (n : Nat) (o : Bool) (s : Nat) (hn : 6 ≤ n) (hs : s < 13) :
    pathDelta (gadget n o) s = 2*n+deltaOffset o s := by
  have hi : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 := by omega
  cases o <;> rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst s <;> simp [pathDelta, gadget, deltaOffset, adiff] <;> omega

theorem gadget_cross (n : Nat) (o : Bool) (s : Nat) (hn : 6 ≤ n) (hs : s < 13) :
    Crosses (n+6) (gadget n o s) (gadget n o (s+1)) := by
  have hi : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 := by omega
  cases o <;> rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst s <;> simp [gadget, Crosses] <;> omega

def oldIndex (j i : Nat) : Nat := if i ≤ j then i+2 else i+14
def extraIndex (j u : Nat) : Nat := if u < 2 then u else j+u+1

def d7Fn (n j : Nat) (o : Bool) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < 2 then extraValue n (extraCode o i)
  else if j+3 ≤ i ∧ i < j+15 then extraValue n (extraCode o (i-j-1))
  else f (if i < j+3 then i-2 else i-14)+7

theorem oldIndex_bound (n j i : Nat) (hi : i < 2*n) : oldIndex j i < 2*(n+7) := by
  dsimp [oldIndex]
  split <;> omega

theorem extraIndex_bound (n j u : Nat) (hn : 0 < n) (hj : j < 2*n-1) (hu : u < 14) :
    extraIndex j u < 2*(n+7) := by
  dsimp [extraIndex]
  split <;> omega

theorem d7Fn_old (n j i : Nat) (o : Bool) (f : Nat → Nat) :
    d7Fn n j o f (oldIndex j i) = f i+7 := by
  dsimp [oldIndex]
  split
  · next h =>
      have h₀ : ¬i+2 < 2 := by omega
      have h₁ : ¬(j+3 ≤ i+2 ∧ i+2 < j+15) := by omega
      have h₂ : i+2 < j+3 := by omega
      simp only [d7Fn, if_neg h₀, if_neg h₁, if_pos h₂, Nat.add_sub_cancel]
  · next h =>
      have h₀ : ¬i+14 < 2 := by omega
      have h₁ : ¬(j+3 ≤ i+14 ∧ i+14 < j+15) := by omega
      have h₂ : ¬i+14 < j+3 := by omega
      simp only [d7Fn, if_neg h₀, if_neg h₁, if_neg h₂, Nat.add_sub_cancel]

theorem d7Fn_extra (n j u : Nat) (o : Bool) (f : Nat → Nat) (hu : u < 14) :
    d7Fn n j o f (extraIndex j u) = extraValue n (extraCode o u) := by
  dsimp [extraIndex]
  split
  · next h => simp [d7Fn, h]
  · next h =>
      have h₀ : ¬j+u+1 < 2 := by omega
      have h₁ : j+3 ≤ j+u+1 ∧ j+u+1 < j+15 := by omega
      have h₂ : j+u+1-j-1 = u := by omega
      simp only [d7Fn, if_neg h₀, if_pos h₁, h₂]

theorem d7_vertex_cases (n j i : Nat) (hj : j < 2*n-1) (hi : i < 2*(n+7)) :
    (∃ p, p < 2*n ∧ i = oldIndex j p) ∨ (∃ u, u < 14 ∧ i = extraIndex j u) := by
  by_cases h₀ : i < 2
  · right
    exact ⟨i, by omega, by simp [extraIndex, h₀]⟩
  · by_cases h₁ : j+3 ≤ i ∧ i < j+15
    · right
      refine ⟨i-j-1, by omega, ?_⟩
      dsimp [extraIndex]
      split <;> omega
    · left
      by_cases h₂ : i < j+3
      · refine ⟨i-2, by omega, ?_⟩
        dsimp [oldIndex]
        split <;> omega
      · refine ⟨i-14, by omega, ?_⟩
        dsimp [oldIndex]
        split <;> omega

section Construction

variable {n j : Nat} (w : BalancedFn n 5) (o : Bool) (hn : 6 ≤ n)
  (hj : j < 2*n-1)

include hn hj

local notation "F" => d7Fn n j o w.f

 theorem d7Fn_vb (i : Nat) (hi : i < 2*(n+7)) : F i < 2*(n+7) := by
  rcases d7_vertex_cases n j i hj hi with ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [d7Fn_old]
    have := w.vb p hp
    omega
  · rw [d7Fn_extra n j u o w.f hu]
    exact extraValue_bound n _ (extraCode_bound o hu)

theorem d7Fn_vi (i i' : Nat) (hi : i < 2*(n+7)) (hi' : i' < 2*(n+7))
    (h : F i = F i') : i = i' := by
  rcases d7_vertex_cases n j i hj hi with ⟨p, hp, rfl⟩ | ⟨u, hu, rfl⟩ <;>
    rcases d7_vertex_cases n j i' hj hi' with ⟨p', hp', rfl⟩ | ⟨u', hu', rfl⟩
  · rw [d7Fn_old, d7Fn_old] at h
    have he : w.f p = w.f p' := by omega
    exact congrArg (oldIndex j) (w.vi p p' hp hp' he)
  · rw [d7Fn_old, d7Fn_extra n j u' o w.f hu'] at h
    have := w.vb p hp
    have := extraValue_outside n (extraCode o u')
    omega
  · rw [d7Fn_extra n j u o w.f hu, d7Fn_old] at h
    have := w.vb p' hp'
    have := extraValue_outside n (extraCode o u)
    omega
  · rw [d7Fn_extra n j u o w.f hu, d7Fn_extra n j u' o w.f hu'] at h
    have hc := extraValue_injective n _ _ h
    exact congrArg (extraIndex j) (extraCode_injective o hu hu' hc)

theorem d7Fn_vs (y : Nat) (hy : y < 2*(n+7)) : ∃ i, i < 2*(n+7) ∧ F i = y := by
  by_cases hb : 7 ≤ y ∧ y ≤ 2*n+6
  · obtain ⟨p, hp, he⟩ := w.vs (y-7) (by omega)
    refine ⟨oldIndex j p, oldIndex_bound n j p hp, ?_⟩
    rw [d7Fn_old, he]
    omega
  · obtain ⟨c, hc, hyc⟩ := extraValue_surjective n y hy (by omega)
    obtain ⟨u, hu, huc⟩ := extraCode_surjective o hc
    refine ⟨extraIndex j u, extraIndex_bound n j u (by omega) hj hu, ?_⟩
    rw [d7Fn_extra n j u o w.f hu, huc, hyc]

end Construction

def oldEdgeIndex (j p : Nat) : Nat := if p < j then p+2 else p+14
def outerEdgeIndex (j u : Nat) : Nat := if u < 13 then j+2+u else 0

theorem oldEdgeIndex_bound (n j p : Nat) (hp : p < 2*n-1) :
    oldEdgeIndex j p < 2*(n+7)-1 := by
  dsimp [oldEdgeIndex]
  split <;> omega

theorem outerEdgeIndex_bound (n j u : Nat) (hj : j < 2*n-1) (hu : u < 14) :
    outerEdgeIndex j u < 2*(n+7)-1 := by
  dsimp [outerEdgeIndex]
  split <;> omega

theorem d7_edge_cases (n j e : Nat) (hj : j < 2*n-1) (he : e < 2*(n+7)-1) :
    (∃ p, p < 2*n-1 ∧ p ≠ j ∧ e = oldEdgeIndex j p) ∨
      e = 1 ∨ (∃ u, u < 14 ∧ e = outerEdgeIndex j u) := by
  by_cases h₀ : e = 0
  · right; right
    exact ⟨13, by omega, by simp [outerEdgeIndex, h₀]⟩
  · by_cases h₁ : e = 1
    · exact Or.inr (Or.inl h₁)
    · by_cases h₂ : e < j+2
      · left
        refine ⟨e-2, by omega, by omega, ?_⟩
        dsimp [oldEdgeIndex]
        split <;> omega
      · by_cases h₃ : e < j+15
        · right; right
          refine ⟨e-j-2, by omega, ?_⟩
          dsimp [outerEdgeIndex]
          split <;> omega
        · left
          refine ⟨e-14, by omega, by omega, ?_⟩
          dsimp [oldEdgeIndex]
          split <;> omega

section Edges
variable {n j : Nat} (w : BalancedFn n 5) (o : Bool) (hn : 6 ≤ n)
  (hj : j < 2*n-1)
  (hstart : w.f j = if o then 0 else 2*n-1)
  (hfinish : w.f (j+1) = if o then 2*n-1 else 0)
include hn hj hstart hfinish
local notation "F" => d7Fn n j o w.f

theorem d7Fn_gadget (s : Nat) (hs : s ≤ 13) : F (j+2+s) = gadget n o s := by
  by_cases hz : s = 0
  · subst s
    have hidx : oldIndex j j = j+2 := by simp [oldIndex]
    have hv := d7Fn_old n j j o w.f
    rw [hidx, hstart] at hv
    have hg := (gadget_endpoints n o).1
    cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at * <;> omega
  · by_cases ht : s = 13
    · subst s
      have hidx : oldIndex j (j+1) = j+15 := by simp [oldIndex]
      have hv := d7Fn_old n j (j+1) o w.f
      rw [hidx, hfinish] at hv
      have hg := (gadget_endpoints n o).2
      have hindex : j+2+13 = j+15 := by omega
      rw [hindex]
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at * <;> omega
    · have hu : s+1 < 14 := by omega
      have hidx : extraIndex j (s+1) = j+2+s := by
        dsimp [extraIndex]
        split <;> omega
      have hv := d7Fn_extra n j (s+1) o w.f hu
      rw [hidx, gadget_extra n o s (by omega) (by omega)] at hv
      exact hv

theorem d7Fn_old_delta (p : Nat) (hp : p < 2*n-1) (hne : p ≠ j) :
    pathDelta F (oldEdgeIndex j p) = pathDelta w.f p := by
  have h₀ : oldEdgeIndex j p = oldIndex j p := by
    dsimp [oldEdgeIndex, oldIndex]
    split <;> split <;> omega
  have h₁ : oldEdgeIndex j p+1 = oldIndex j (p+1) := by
    dsimp [oldEdgeIndex, oldIndex]
    split <;> split <;> omega
  simp only [pathDelta]
  rw [h₁, h₀, d7Fn_old, d7Fn_old, adiff_add]

theorem d7Fn_outer_delta (u : Nat) (hu : u < 14) :
    pathDelta F (outerEdgeIndex j u) = 2*n+outerCode o u := by
  by_cases hg : u < 13
  · have h₀ := d7Fn_gadget w o hn hj hstart hfinish u (by omega)
    have h₁ := d7Fn_gadget w o hn hj hstart hfinish (u+1) (by omega)
    have hd := gadget_delta n o u hn hg
    have hi : j+2+u+1 = j+2+(u+1) := by omega
    simp only [outerEdgeIndex, if_pos hg, outerCode, pathDelta, hi, h₀, h₁] at *
    exact hd
  · have hu₁ : u = 13 := by omega
    subst u
    have hc := extraCode_first o
    have h₀ := d7Fn_extra n j 0 o w.f (by omega)
    have h₁ := d7Fn_extra n j 1 o w.f (by omega)
    simp only [extraIndex, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte] at h₀ h₁
    rw [hc.1] at h₀
    rw [hc.2] at h₁
    simp only [outerEdgeIndex, outerCode, pathDelta]
    dsimp [extraValue] at h₀ h₁
    simp only [show ¬13 < 13 by omega, ↓reduceIte, Nat.zero_add]
    rw [h₀, h₁]
    dsimp [adiff]
    omega

theorem d7Fn_bridge_delta : pathDelta F 1 = 2*n-1 := by
  have h₀ := d7Fn_extra n j 1 o w.f (by omega)
  have h₁ := d7Fn_old n j 0 o w.f
  have hc := (extraCode_first o).2
  simp only [extraIndex, show 1 < 2 by omega, ↓reduceIte] at h₀
  simp only [oldIndex, Nat.zero_le, ↓reduceIte, Nat.zero_add, w.first] at h₁
  rw [hc] at h₀
  simp [pathDelta, h₀, h₁, extraValue, adiff]
  omega

theorem d7_old_maximum : pathDelta w.f j = 2*n-1 := by
  simp only [pathDelta, hstart, hfinish]
  cases o <;> simp [adiff]

theorem d7_old_nonmax (p : Nat) (hp : p < 2*n-1) (hne : p ≠ j) :
    1 ≤ pathDelta w.f p ∧ pathDelta w.f p < 2*n-1 := by
  have hr := w.eb p hp
  have hm := d7_old_maximum w o hn hj hstart hfinish
  have he : pathDelta w.f p ≠ 2*n-1 := by
    intro h
    exact hne (w.ei p j hp hj (by omega))
  omega

theorem d7Fn_eb (e : Nat) (he : e < 2*(n+7)-1) :
    1 ≤ pathDelta F e ∧ pathDelta F e < 2*(n+7) := by
  rcases d7_edge_cases n j e hj he with ⟨p, hp, hne, rfl⟩ | rfl | ⟨u, hu, rfl⟩
  · rw [d7Fn_old_delta w o hn hj hstart hfinish p hp hne]
    have := w.eb p hp
    omega
  · rw [d7Fn_bridge_delta w o hn hj hstart hfinish]
    omega
  · rw [d7Fn_outer_delta w o hn hj hstart hfinish u hu]
    have := outerCode_bound o hu
    omega

theorem d7Fn_ei (e d : Nat) (he : e < 2*(n+7)-1) (hd : d < 2*(n+7)-1)
    (h : pathDelta F e = pathDelta F d) : e = d := by
  rcases d7_edge_cases n j e hj he with ⟨p, hp, hne, rfl⟩ | rfl | ⟨u, hu, rfl⟩ <;>
    rcases d7_edge_cases n j d hj hd with ⟨p', hp', hne', rfl⟩ | rfl | ⟨u', hu', rfl⟩
  · rw [d7Fn_old_delta w o hn hj hstart hfinish p hp hne,
      d7Fn_old_delta w o hn hj hstart hfinish p' hp' hne'] at h
    exact congrArg (oldEdgeIndex j) (w.ei p p' hp hp' h)
  · rw [d7Fn_old_delta w o hn hj hstart hfinish p hp hne,
      d7Fn_bridge_delta w o hn hj hstart hfinish] at h
    have := d7_old_nonmax w o hn hj hstart hfinish p hp hne
    omega
  · rw [d7Fn_old_delta w o hn hj hstart hfinish p hp hne,
      d7Fn_outer_delta w o hn hj hstart hfinish u' hu'] at h
    have := w.eb p hp
    omega
  · rw [d7Fn_bridge_delta w o hn hj hstart hfinish,
      d7Fn_old_delta w o hn hj hstart hfinish p' hp' hne'] at h
    have := d7_old_nonmax w o hn hj hstart hfinish p' hp' hne'
    omega
  · rfl
  · rw [d7Fn_bridge_delta w o hn hj hstart hfinish,
      d7Fn_outer_delta w o hn hj hstart hfinish u' hu'] at h
    omega
  · rw [d7Fn_outer_delta w o hn hj hstart hfinish u hu,
      d7Fn_old_delta w o hn hj hstart hfinish p' hp' hne'] at h
    have := w.eb p' hp'
    omega
  · rw [d7Fn_outer_delta w o hn hj hstart hfinish u hu,
      d7Fn_bridge_delta w o hn hj hstart hfinish] at h
    omega
  · rw [d7Fn_outer_delta w o hn hj hstart hfinish u hu,
      d7Fn_outer_delta w o hn hj hstart hfinish u' hu'] at h
    have hc : outerCode o u = outerCode o u' := by omega
    exact congrArg (outerEdgeIndex j) (outerCode_injective o hu hu' hc)

theorem d7Fn_es (y : Nat) (hy₀ : 1 ≤ y) (hy₁ : y < 2*(n+7)) :
    ∃ e, e < 2*(n+7)-1 ∧ pathDelta F e = y := by
  by_cases hl : y < 2*n-1
  · obtain ⟨p, hp, hep⟩ := w.es y hy₀ (by omega)
    have hne : p ≠ j := by
      intro heq
      subst p
      have := d7_old_maximum w o hn hj hstart hfinish
      omega
    refine ⟨oldEdgeIndex j p, oldEdgeIndex_bound n j p hp, ?_⟩
    rw [d7Fn_old_delta w o hn hj hstart hfinish p hp hne, hep]
  · by_cases hm : y = 2*n-1
    · refine ⟨1, by omega, ?_⟩
      rw [d7Fn_bridge_delta w o hn hj hstart hfinish, hm]
    · obtain ⟨u, hu, huc⟩ := outerCode_surjective o (c := y-2*n) (by omega)
      refine ⟨outerEdgeIndex j u, outerEdgeIndex_bound n j u hj hu, ?_⟩
      rw [d7Fn_outer_delta w o hn hj hstart hfinish u hu, huc]
      omega

theorem d7Fn_old_cross (p : Nat) (hp : p < 2*n-1) (hne : p ≠ j) :
    Crosses (n+6) (F (oldEdgeIndex j p)) (F (oldEdgeIndex j p+1)) := by
  have h₀ : oldEdgeIndex j p = oldIndex j p := by
    dsimp [oldEdgeIndex, oldIndex]
    split <;> split <;> omega
  have h₁ : oldEdgeIndex j p+1 = oldIndex j (p+1) := by
    dsimp [oldEdgeIndex, oldIndex]
    split <;> split <;> omega
  rw [h₁, h₀, d7Fn_old, d7Fn_old]
  have hc := w.cross p hp
  dsimp [Crosses] at *
  omega

theorem d7Fn_outer_cross (u : Nat) (hu : u < 14) :
    Crosses (n+6) (F (outerEdgeIndex j u)) (F (outerEdgeIndex j u+1)) := by
  by_cases hg : u < 13
  · have h₀ := d7Fn_gadget w o hn hj hstart hfinish u (by omega)
    have h₁ := d7Fn_gadget w o hn hj hstart hfinish (u+1) (by omega)
    have hi : j+2+u+1 = j+2+(u+1) := by omega
    simp only [outerEdgeIndex, if_pos hg, hi, h₀, h₁]
    exact gadget_cross n o u hn hg
  · have h₀ := d7Fn_extra n j 0 o w.f (by omega)
    have h₁ := d7Fn_extra n j 1 o w.f (by omega)
    have hc := extraCode_first o
    simp only [extraIndex, show 0 < 2 by omega, show 1 < 2 by omega, ↓reduceIte] at h₀ h₁
    rw [hc.1] at h₀
    rw [hc.2] at h₁
    simp only [outerEdgeIndex, if_neg hg, Nat.zero_add, h₀, h₁]
    simp [Crosses, extraValue]
    omega

theorem d7Fn_bridge_cross : Crosses (n+6) (F 1) (F 2) := by
  have h₀ := d7Fn_extra n j 1 o w.f (by omega)
  have h₁ := d7Fn_old n j 0 o w.f
  have hc := (extraCode_first o).2
  simp only [extraIndex, show 1 < 2 by omega, ↓reduceIte] at h₀
  simp only [oldIndex, Nat.zero_le, ↓reduceIte, Nat.zero_add, w.first] at h₁
  rw [hc] at h₀
  rw [h₀, h₁]
  simp [Crosses, extraValue]
  omega

theorem d7Fn_cross (e : Nat) (he : e < 2*(n+7)-1) :
    Crosses (n+7-1) (F e) (F (e+1)) := by
  have hc : n+7-1 = n+6 := by omega
  rw [hc]
  rcases d7_edge_cases n j e hj he with ⟨p, hp, hne, rfl⟩ | rfl | ⟨u, hu, rfl⟩
  · exact d7Fn_old_cross w o hn hj hstart hfinish p hp hne
  · exact d7Fn_bridge_cross w o hn hj hstart hfinish
  · exact d7Fn_outer_cross w o hn hj hstart hfinish u hu

theorem d7Fn_first : F 0 = 5 := by
  have h₀ := d7Fn_extra n j 0 o w.f (by omega)
  have hc := (extraCode_first o).1
  simp only [extraIndex, Nat.zero_lt_succ, ↓reduceIte] at h₀
  rw [hc] at h₀
  simpa [extraValue] using h₀

theorem d7Fn_last : F (2*(n+7)-1) = (n+7)+5 := by
  have hi : oldIndex j (2*n-1) = 2*(n+7)-1 := by
    dsimp [oldIndex]
    split <;> omega
  have hv := d7Fn_old n j (2*n-1) o w.f
  rw [hi, w.last] at hv
  omega

def witness : BalancedFn (n+7) 5 where
  f := F
  vb := d7Fn_vb w o hn hj
  vi := d7Fn_vi w o hn hj
  vs := d7Fn_vs w o hn hj
  eb := d7Fn_eb w o hn hj hstart hfinish
  ei := d7Fn_ei w o hn hj hstart hfinish
  es := d7Fn_es w o hn hj hstart hfinish
  cross := d7Fn_cross w o hn hj hstart hfinish
  first := d7Fn_first w o hn hj hstart hfinish
  last := d7Fn_last w o hn hj hstart hfinish

theorem d7Fn_maximum : pathDelta F (j+12) = 2*(n+7)-1 := by
  have hd := d7Fn_outer_delta w o hn hj hstart hfinish 10 (by omega)
  have hi : outerEdgeIndex j 10 = j+12 := by simp [outerEdgeIndex]
  rw [hi, outerCode_maximum] at hd
  omega

end Edges

theorem d7Maximum {n j : Nat} (hn : 6 ≤ n)
    (hmax : HasBalancedMaximum n 5 j) : HasBalancedMaximum (n+7) 5 (j+12) := by
  obtain ⟨xs, hB, hj, hm⟩ := hmax
  let w := BalancedFn.ofBalanced (by omega : 0 < n) hB
  have hw : pathDelta w.f j = 2*n-1 := by
    simpa only [pathDelta, BalancedFn.ofBalanced, path_edge xs hj] using hm
  have hb₀ := w.vb j (by omega)
  have hb₁ := w.vb (j+1) (by omega)
  have hend := max_edge_endpoints (by omega : w.f j ≤ 2*n-1)
    (by omega : w.f (j+1) ≤ 2*n-1) hw
  rcases hend with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · let z := witness w true hn hj h₀ h₁
    apply balancedMaximum_of_fn z (by omega) (by omega)
    exact d7Fn_maximum w true hn hj h₀ h₁
  · let z := witness w false hn hj h₀ h₁
    apply balancedMaximum_of_fn z (by omega) (by omega)
    exact d7Fn_maximum w false hn hj h₀ h₁

def seeds : List (List Nat) := [
  [5, 12, 0, 15, 1, 14, 4, 10, 6, 9, 7, 8, 3, 11, 2, 13],
  [5, 9, 3, 15, 0, 14, 1, 10, 7, 8, 6, 11, 4, 12, 2, 13],
  [5, 9, 4, 11, 0, 15, 1, 14, 2, 10, 7, 8, 6, 12, 3, 13],
  [5, 8, 7, 9, 3, 15, 0, 14, 1, 10, 6, 11, 4, 12, 2, 13],
  [5, 8, 7, 9, 4, 11, 0, 15, 1, 14, 2, 10, 6, 12, 3, 13],
  [5, 8, 7, 9, 4, 11, 3, 15, 0, 14, 1, 10, 6, 12, 2, 13],
  [5, 8, 7, 9, 4, 11, 3, 14, 0, 15, 2, 12, 6, 10, 1, 13],
  [5, 8, 7, 9, 4, 12, 6, 10, 3, 15, 0, 14, 1, 11, 2, 13],
  [5, 8, 7, 9, 4, 11, 3, 12, 6, 10, 0, 15, 1, 14, 2, 13],
  [5, 8, 7, 9, 3, 10, 6, 11, 2, 12, 4, 15, 0, 14, 1, 13],
  [5, 8, 7, 9, 4, 11, 2, 10, 6, 12, 1, 14, 0, 15, 3, 13],
  [5, 8, 7, 9, 4, 11, 3, 14, 2, 12, 6, 10, 1, 15, 0, 13]
  ]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_certificates : ∀ i : Fin 12,
    Balanced 8 5 (seeds.getD i.val []) ∧
      edgeDiff 15 (seeds.getD i.val []) (i.val+2) = 15 := by decide

theorem seedMaximum {j : Nat} (hj₀ : 2 ≤ j) (hj₁ : j ≤ 13) :
    HasBalancedMaximum 8 5 j := by
  have hi : j-2 < 12 := by omega
  have hc := seed_certificates ⟨j-2, hi⟩
  refine ⟨seeds.getD (j-2) [], hc.1, by omega, ?_⟩
  have he : j-2+2 = j := by omega
  simpa only [he] using hc.2

theorem iteratedMaximum {j : Nat} (hj₀ : 2 ≤ j) (hj₁ : j ≤ 13) (t : Nat) :
    HasBalancedMaximum (8+7*t) 5 (j+12*t) := by
  induction t with
  | zero => simpa using seedMaximum hj₀ hj₁
  | succ t ih =>
      have hd := d7Maximum (by omega : 6 ≤ 8+7*t) ih
      have hn : 8+7*t+7 = 8+7*(t+1) := by omega
      have hj : j+12*t+12 = j+12*(t+1) := by omega
      simpa only [hn, hj] using hd

theorem commonMaximum {r j : Nat} (hj₀ : 2 ≤ j) (hj₁ : j ≤ 13+12*r) :
    HasBalancedMaximum (8+7*r) 5 j := by
  let t := (j-2)/12
  let j₀ := (j-2)%12+2
  have ht : t ≤ r := by dsimp [t]; omega
  have hj₀l : 2 ≤ j₀ := by dsimp [j₀]; omega
  have hj₀u : j₀ ≤ 13 := by dsimp [j₀]; omega
  have hidx : j₀+12*t = j := by dsimp [j₀, t]; omega
  have hs := iteratedMaximum hj₀l hj₀u t
  have hext : 7*(r-t) = 0 ∨ 5 < 7*(r-t) := by omega
  have hr := tailMaximum_zero_or (t := 7*(r-t)) (by omega : 0 < 8+7*t)
    (by omega : 5 < 8+7*t) hext hs
  have hn : 8+7*t+7*(r-t) = 8+7*r := by omega
  simpa only [hn, hidx] using hr

/-- The checked balanced witness passes through the actual two-leg alpha
construction and the proved attachment theorem for every leg count. -/
theorem transferMaximum {m a j k : Nat} (ha : a < m)
    (hB : HasBalancedMaximum m a j) (hP : HasHole m (a+3)) (hk : 2 ≤ k) :
    MaximumAt k (2*m+1) (j+2) := by
  obtain ⟨B, hB, hj, hm⟩ := hB
  obtain ⟨P, hP⟩ := hP
  exact Transfer.maximum_any_legs ha hB hP hk hj hm

theorem smallZeroSeed : HasBalancedMaximum 1 0 0 := by
  refine ⟨[0,1], ?_, ?_, ?_⟩ <;> decide

theorem smallOneSeed : HasBalancedMaximum 3 1 1 := by
  refine ⟨[1,5,0,3,2,4], ?_, ?_, ?_⟩ <;> decide

theorem smallSecondMaximum {m k : Nat} (hm : 3 ≤ m) (hk : 2 ≤ k)
    (hP : HasHole m 3) : MaximumAt k (2*m+1) 2 := by
  have he := tailMaximum (t := m-1) (by omega : 0 < 1) (by omega : 0 < 1)
    (by omega : 0 < m-1) smallZeroSeed
  have hn : 1+(m-1) = m := by omega
  rw [hn] at he
  exact transferMaximum (by omega) he hP hk

theorem smallThirdMaximum {m k : Nat} (hm : 5 ≤ m) (hk : 2 ≤ k)
    (hP : HasHole m 4) : MaximumAt k (2*m+1) 3 := by
  have he := tailMaximum (t := m-3) (by omega : 0 < 3) (by omega : 1 < 3)
    (by omega : 1 < m-3) smallOneSeed
  have hn : 3+(m-3) = m := by omega
  rw [hn] at he
  exact transferMaximum (by omega) he hP hk

/-- The old asymptotic 6/7 interval is obtained from the twelve finite seeds,
D7 iteration, tail extension, and the actual spider transfer. -/
theorem sixMaximum {m k e : Nat} (hm : 14 ≤ m) (hk : 2 ≤ k)
    (he₀ : 4 ≤ e) (he₁ : e < 12*(m/7)-8) (hP : HasHole m 8) :
    MaximumAt k (2*m+1) e := by
  let r := m/7-2
  let t := m-(8+7*r)
  have hr : 2 ≤ e-2 ∧ e-2 ≤ 13+12*r := by dsimp [r]; omega
  have hs := commonMaximum hr.1 hr.2
  have ht : 5 < t := by dsimp [t, r]; omega
  have hext := tailMaximum (t := t) (by omega : 0 < 8+7*r)
    (by omega : 5 < 8+7*r) ht hs
  have hn : 8+7*r+t = m := by dsimp [t, r]; omega
  rw [hn] at hext
  have hres := transferMaximum (by omega : 5 < m) hext hP hk
  have hi : e-2+2 = e := by omega
  simpa only [hi] using hres

/-- General prepend interval. This single theorem also applies to each finite
bridge parameter for which the displayed inequality is checked. -/
theorem prependIntervalMaximum {m r k e : Nat} (hlegal : 14*r+11 ≤ m)
    (hk : 2 ≤ k) (he₀ : 2*m-12-14*r ≤ e) (he₁ : e < 2*m-2*r)
    (hP : HasHole m (m-7*r)) : MaximumAt k (2*m+1) e := by
  let t := m-(8+7*r)
  let j := e-2*t-2
  have hj : 2 ≤ j ∧ j ≤ 13+12*r := by dsimp [j, t]; omega
  have hs := commonMaximum hj.1 hj.2
  have ht : (8+7*r)-5 ≤ t := by dsimp [t]; omega
  have hp := prependMaximum (t := t) (by omega : 0 < 8+7*r)
    (by omega : 5 < 8+7*r) ht hs
  have hn : 8+7*r+t = m := by dsimp [t]; omega
  rw [hn] at hp
  have hh : 5+t+3 = m-7*r := by dsimp [t]; omega
  have hPh : HasHole m (5+t+3) := by rw [hh]; exact hP
  have ha : 5+t < m := by dsimp [t]; omega
  have hres := transferMaximum ha hp hPh hk
  have hi : j+2*t+2 = e := by dsimp [j, t]; omega
  simpa only [hi] using hres

def rounds (m : Nat) : Nat := (m+15)/21

theorem twentyOne_conditions {m : Nat} (hm : 53 ≤ m) :
    3 ≤ rounds m ∧ 14*rounds m+11 ≤ m ∧
      3 ≤ m-7*rounds m ∧ 3*(m-7*rounds m) ≤ 2*m+5 ∧
      m ≠ 2*(m-7*rounds m)-3 := by
  dsimp [rounds]
  omega

theorem twentyOneMaximum {m k e : Nat} (hm : 53 ≤ m) (hk : 2 ≤ k)
    (he₀ : 2*m-12-14*rounds m ≤ e) (he₁ : e < 2*m-2*rounds m)
    (hP : HasHole m (m-7*rounds m)) : MaximumAt k (2*m+1) e :=
  prependIntervalMaximum (twentyOne_conditions hm).2.1 hk he₀ he₁ hP

/-- The two infinite path constructions meet, so only the first four radial
edges and the two stated hole paths remain as explicit inputs. -/
theorem prefixMaximum {m k e : Nat} (hm : 53 ≤ m) (hk : 2 ≤ k)
    (hsmall : ∀ i, i < 4 → MaximumAt k (2*m+1) i)
    (h8 : HasHole m 8) (hP : HasHole m (m-7*rounds m))
    (he : e < 2*m-2*rounds m) : MaximumAt k (2*m+1) e := by
  by_cases hs : e < 4
  · exact hsmall e hs
  · by_cases ho : e < 12*(m/7)-8
    · exact sixMaximum (by omega) hk (by omega) ho h8
    · apply twentyOneMaximum hm hk ?_ he hP
      dsimp [rounds]
      omega

end Spider.Paths.D7
