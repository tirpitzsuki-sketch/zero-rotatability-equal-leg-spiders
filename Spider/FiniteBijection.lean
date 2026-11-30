import Spider.Semantics

namespace Spider

theorem perm_of_nodup_mem_iff {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  simp only [hx.count, hy.count, hm a]

theorem nodup_map_of_injOn {α β : Type} {xs : List α} (f : α → β)
    (hn : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun {a b} ha hb hne heq => hne (hi a ha b hb heq)) hn

theorem map_range_perm_range' (n lo : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → lo ≤ f i ∧ f i < lo+n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hs : ∀ y, lo ≤ y → y < lo+n → ∃ i, i < n ∧ f i = y) :
    ((List.range n).map f).Perm (List.range' lo n) := by
  apply perm_of_nodup_mem_iff
  · apply nodup_map_of_injOn f List.nodup_range
    intro a ha b hbb h
    exact hi a b (List.mem_range.mp ha) (List.mem_range.mp hbb) h
  · exact List.nodup_range'
  · intro a
    constructor
    · intro ha
      obtain ⟨i, hi', hia⟩ := List.mem_map.mp ha
      have hbi := hb i (List.mem_range.mp hi')
      rw [List.mem_range'_1]
      omega
    · intro ha
      have hr := List.mem_range'_1.mp ha
      obtain ⟨i, hi', hia⟩ := hs a hr.1 hr.2
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi', hia⟩

theorem map_range_perm_range (n : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → f i < n)
    (hi : ∀ i j, i < n → j < n → f i = f j → i = j)
    (hs : ∀ y, y < n → ∃ i, i < n ∧ f i = y) :
    ((List.range n).map f).Perm (List.range n) := by
  simpa [List.range_eq_range'] using
    map_range_perm_range' n 0 f (fun i h => ⟨Nat.zero_le _, by simpa using hb i h⟩)
      hi (fun y _ h => hs y (by simpa using h))

def labelsFrom (q : Nat) (f : Nat → Nat) : List Nat := (List.range (q+1)).map f

theorem labelsFrom_getD {q i : Nat} (f : Nat → Nat) (hi : i ≤ q) :
    (labelsFrom q f).getD i 0 = f i := by
  unfold labelsFrom
  rw [getD_map_valid f (by simp; omega) 0 0]
  simp [show i < q+1 by omega]

theorem graceful_of_bijections (k l : Nat) (f : Nat → Nat)
    (vb : ∀ i, i ≤ k*l → f i ≤ k*l)
    (vi : ∀ i j, i ≤ k*l → j ≤ k*l → f i = f j → i = j)
    (vs : ∀ y, y ≤ k*l → ∃ i, i ≤ k*l ∧ f i = y)
    (eb : ∀ e, e < k*l → 1 ≤ adiff (f (parent l e)) (f (e+1)) ∧
      adiff (f (parent l e)) (f (e+1)) ≤ k*l)
    (ei : ∀ e d, e < k*l → d < k*l →
      adiff (f (parent l e)) (f (e+1)) = adiff (f (parent l d)) (f (d+1)) → e=d)
    (es : ∀ y, 1 ≤ y → y ≤ k*l → ∃ e, e < k*l ∧
      adiff (f (parent l e)) (f (e+1)) = y) :
    Graceful k l (labelsFrom (k*l) f) := by
  constructor
  · apply map_range_perm_range
    · intro i hi
      have := vb i (by omega)
      omega
    · intro i j hi hj h
      exact vi i j (by omega) (by omega) h
    · intro y hy
      obtain ⟨i, hi, hiy⟩ := vs y (by omega)
      exact ⟨i, by omega, hiy⟩
  · have heq : edgeDiffs k l (labelsFrom (k*l) f) =
        (List.range (k*l)).map (fun e => adiff (f (parent l e)) (f (e+1))) := by
      apply List.map_congr_left
      intro e he
      have hep : e < k*l := List.mem_range.mp he
      have hp := parent_le l e
      unfold edgeDiff
      rw [labelsFrom_getD f (by omega), labelsFrom_getD f (by omega)]
    rw [heq]
    apply map_range_perm_range'
    · intro e he
      have := eb e he
      omega
    · exact ei
    · intro y hy1 hyq
      exact es y hy1 (by omega)

end Spider
