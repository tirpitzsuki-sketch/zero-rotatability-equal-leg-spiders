import Spider.Semantics

/-!
# Alpha extension arithmetic and attachment

`shift` opens an interval of length `h` at `cut`.  `gap` fills that
interval in either direction.  All arithmetic statements are uniform in
the parameters; no search bound is used.
-/

namespace Spider.Extension

def shift (cut h x : Nat) : Nat := if x ≤ cut then x else x + h

def gap (reverse : Bool) (cut h x : Nat) : Nat :=
  if reverse then cut + h + 1 - x else cut + x

theorem shift_injective {cut h x y : Nat} (he : shift cut h x = shift cut h y) :
    x = y := by
  unfold shift at he
  split at he <;> split at he <;> omega

theorem shift_bound {cut h q x : Nat} (hx : x ≤ q) : shift cut h x ≤ q + h := by
  unfold shift
  split <;> omega

theorem shift_outside_gap (cut h x : Nat) :
    shift cut h x ≤ cut ∨ cut + h < shift cut h x := by
  unfold shift
  split <;> omega

theorem shift_surjective {cut h q y : Nat} (hc : cut ≤ q)
    (hy : y ≤ q + h) (hout : y ≤ cut ∨ cut + h < y) :
    ∃ x, x ≤ q ∧ shift cut h x = y := by
  rcases hout with hlo | hhi
  · refine ⟨y, by omega, ?_⟩
    simp [shift, hlo]
  · refine ⟨y-h, by omega, ?_⟩
    have ht : ¬ y-h ≤ cut := by omega
    simp only [shift, if_neg ht]
    omega

@[simp] theorem shift_zero (cut h : Nat) : shift cut h 0 = 0 := by
  simp [shift]

@[simp] theorem shift_cut (cut h : Nat) : shift cut h cut = cut := by
  simp [shift]

@[simp] theorem shift_cut_succ (cut h : Nat) :
    shift cut h (cut+1) = cut+h+1 := by
  unfold shift
  split <;> omega

theorem shift_cross_difference {cut h x y : Nat} (hc : Crosses cut x y) :
    adiff (shift cut h x) (shift cut h y) = adiff x y + h := by
  rcases hc with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hny : ¬y ≤ cut := by omega
    simp only [shift, if_pos hx, if_neg hny, adiff]
    omega
  · have hnx : ¬x ≤ cut := by omega
    simp only [shift, if_pos hy, if_neg hnx, adiff]
    omega

theorem gap_range {reverse : Bool} {cut h x : Nat} (hx : 1 ≤ x) (hh : x ≤ h) :
    cut < gap reverse cut h x ∧ gap reverse cut h x ≤ cut+h := by
  cases reverse <;> simp only [gap, Bool.false_eq_true, if_false, if_true] <;> omega

theorem gap_injective {reverse : Bool} {cut h x y : Nat}
    (hx : x ≤ h) (hy : y ≤ h)
    (he : gap reverse cut h x = gap reverse cut h y) : x = y := by
  cases reverse <;> simp only [gap, Bool.false_eq_true, if_false, if_true] at he <;> omega

theorem gap_surjective {reverse : Bool} {cut h y : Nat}
    (hlo : cut < y) (hhi : y ≤ cut+h) :
    ∃ x, 1 ≤ x ∧ x ≤ h ∧ gap reverse cut h x = y := by
  cases reverse
  · refine ⟨y-cut, by omega, by omega, ?_⟩
    simp only [gap, Bool.false_eq_true, if_false]
    omega
  · refine ⟨cut+h+1-y, by omega, by omega, ?_⟩
    simp only [gap, if_true]
    omega

theorem gap_difference {reverse : Bool} {cut h x y : Nat}
    (hx : x ≤ h) (hy : y ≤ h) :
    adiff (gap reverse cut h x) (gap reverse cut h y) = adiff x y := by
  cases reverse <;> simp only [gap, Bool.false_eq_true, if_false, if_true, adiff] <;> omega

theorem shift_gap_disjoint {reverse : Bool} {cut h x y : Nat}
    (hy : 1 ≤ y) (hh : y ≤ h) : shift cut h x ≠ gap reverse cut h y := by
  have hs := shift_outside_gap cut h x
  have hg := gap_range (reverse := reverse) (cut := cut) hy hh
  omega

theorem center_alignment {reverse : Bool} {cut h center : Nat}
    (hc : center = if reverse then cut+1 else cut) :
    shift cut h center = gap reverse cut h 0 := by
  cases reverse <;> simp_all [gap]

theorem maximum_preserved {cut h q : Nat} (hc : cut < q) :
    adiff (shift cut h 0) (shift cut h q) = q+h := by
  apply (shift_cross_difference (h := h) (Or.inl ⟨by omega, hc⟩)).trans
  simp [adiff]

/- Exact interval bijections, including the empty added interval `h = 0`. -/

structure IntervalBijection {α : Type} (f : α → Nat) (lo hi : Nat) : Prop where
  bound : ∀ a, lo ≤ f a ∧ f a ≤ hi
  injective : ∀ a b, f a = f b → a = b
  surjective : ∀ n, lo ≤ n → n ≤ hi → ∃ a, f a = n

def extendLabels {α β : Type} (reverse : Bool) (cut h : Nat)
    (old : α → Nat) (added : β → Nat) : Sum α β → Nat
  | .inl a => shift cut h (old a)
  | .inr b => gap reverse cut h (added b)

theorem extendLabels_bijective {α β : Type} {old : α → Nat} {added : β → Nat}
    {reverse : Bool} {cut h q : Nat} (hc : cut ≤ q)
    (ho : IntervalBijection old 0 q) (hn : IntervalBijection added 1 h) :
    IntervalBijection (extendLabels reverse cut h old added) 0 (q+h) := by
  constructor
  · intro a
    cases a with
    | inl a => exact ⟨Nat.zero_le _, shift_bound (ho.bound a).2⟩
    | inr b =>
      have hg := gap_range (reverse := reverse) (cut := cut) (hn.bound b).1 (hn.bound b).2
      simp only [extendLabels]
      omega
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (ho.injective a b (shift_injective hab))
      | inr b => exact False.elim (shift_gap_disjoint (hn.bound b).1 (hn.bound b).2 hab)
    | inr a =>
      cases b with
      | inl b => exact False.elim (shift_gap_disjoint (hn.bound a).1 (hn.bound a).2 hab.symm)
      | inr b => exact congrArg Sum.inr (hn.injective a b
          (gap_injective (hn.bound a).2 (hn.bound b).2 hab))
  · intro n _ hn'
    by_cases hlo : n ≤ cut
    · obtain ⟨a, ha⟩ := ho.surjective n (Nat.zero_le _) (by omega)
      refine ⟨Sum.inl a, ?_⟩
      simp [extendLabels, ha, shift, hlo]
    · by_cases hhi : n ≤ cut+h
      · obtain ⟨x, hx1, hxh, hxy⟩ := gap_surjective (reverse := reverse) (by omega) hhi
        obtain ⟨b, hb⟩ := hn.surjective x hx1 hxh
        refine ⟨Sum.inr b, ?_⟩
        simp only [extendLabels, hb, hxy]
      · obtain ⟨x, hxq, hxy⟩ := shift_surjective hc hn' (Or.inr (by omega))
        obtain ⟨a, ha⟩ := ho.surjective x (Nat.zero_le _) hxq
        refine ⟨Sum.inl a, ?_⟩
        simp only [extendLabels, ha, hxy]

def extendDifferences {α β : Type} (h : Nat) (old : α → Nat) (added : β → Nat) :
    Sum α β → Nat
  | .inl a => old a+h
  | .inr b => added b

theorem extendDifferences_bijective {α β : Type} {old : α → Nat} {added : β → Nat}
    {h q : Nat} (ho : IntervalBijection old 1 q) (hn : IntervalBijection added 1 h) :
    IntervalBijection (extendDifferences h old added) 1 (q+h) := by
  constructor
  · intro a
    cases a with
    | inl a => have ha := ho.bound a; simp only [extendDifferences]; omega
    | inr b => have hb := hn.bound b; simp only [extendDifferences]; omega
  · intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (ho.injective a b (by simpa [extendDifferences] using hab))
      | inr b =>
        have ha := ho.bound a
        have hb := hn.bound b
        simp only [extendDifferences] at hab
        omega
    | inr a =>
      cases b with
      | inl b =>
        have ha := hn.bound a
        have hb := ho.bound b
        simp only [extendDifferences] at hab
        omega
      | inr b => exact congrArg Sum.inr (hn.injective a b hab)
  · intro n hn1 hnq
    by_cases hh : n ≤ h
    · obtain ⟨b, hb⟩ := hn.surjective n hn1 hh
      exact ⟨Sum.inr b, hb⟩
    · obtain ⟨a, ha⟩ := ho.surjective (n-h) (by omega) (by omega)
      refine ⟨Sum.inl a, ?_⟩
      simp only [extendDifferences, ha]
      omega

theorem perm_of_nodup_mem_iff {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup) (hm : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro a
  have hcx := List.nodup_iff_count.mp hx a
  have hcy := List.nodup_iff_count.mp hy a
  by_cases ha : a ∈ xs
  · have hcpx := List.count_pos_iff.mpr ha
    have hcpy := List.count_pos_iff.mpr ((hm a).mp ha)
    omega
  · have hna : a ∉ ys := fun h => ha ((hm a).mpr h)
    rw [List.count_eq_zero_of_not_mem ha, List.count_eq_zero_of_not_mem hna]

theorem map_nodup_on {xs : List Nat} {f : Nat → Nat} (hn : xs.Nodup)
    (hf : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  have hh := List.Pairwise.and_mem.mp hn
  apply hh.imp
  intro a b hab he
  exact hab.2.2 (hf a hab.1 b hab.2.1 he)

def inflate (reverse : Bool) (cut h : Nat) (seed extra : List Nat) : List Nat :=
  seed.map (shift cut h) ++ extra.map (gap reverse cut h)

theorem inflate_vertices_perm {reverse : Bool} {cut h q : Nat}
    {seed extra : List Nat} (hc : cut ≤ q)
    (hs : seed.Perm (List.range (q+1)))
    (he : extra.Perm (List.range' 1 h)) :
    (inflate reverse cut h seed extra).Perm (List.range (q+h+1)) := by
  have hsb : ∀ x ∈ seed, x ≤ q := by
    intro x hx
    have := List.mem_range.mp (hs.mem_iff.mp hx)
    omega
  have heb : ∀ x ∈ extra, 1 ≤ x ∧ x ≤ h := by
    intro x hx
    have := List.mem_range'_1.mp (he.mem_iff.mp hx)
    omega
  apply perm_of_nodup_mem_iff
  · apply List.nodup_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact map_nodup_on (hs.symm.nodup (List.nodup_range))
        (fun _ _ _ _ h => shift_injective h)
    · exact map_nodup_on (he.symm.nodup (List.nodup_range'))
        (fun a ha b hb hab => gap_injective (heb a ha).2 (heb b hb).2 hab)
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact shift_gap_disjoint (heb y hy).1 (heb y hy).2
  · exact List.nodup_range
  · intro y
    constructor
    · intro hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := shift_bound (h := h) (cut := cut) (hsb x hx)
        exact List.mem_range.mpr (by omega)
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        have := gap_range (reverse := reverse) (cut := cut) (heb x hx).1 (heb x hx).2
        exact List.mem_range.mpr (by omega)
    · intro hy
      have hyq : y ≤ q+h := by have := List.mem_range.mp hy; omega
      by_cases hyc : y ≤ cut
      · obtain ⟨x, hx, hxy⟩ := shift_surjective hc hyq (Or.inl hyc)
        apply List.mem_append.mpr
        apply Or.inl
        apply List.mem_map.mpr
        exact ⟨x, hs.mem_iff.mpr (List.mem_range.mpr (by omega)), hxy⟩
      · by_cases hyh : y ≤ cut+h
        · obtain ⟨x, hx1, hxh, hxy⟩ := gap_surjective (reverse := reverse) (by omega) hyh
          apply List.mem_append.mpr
          apply Or.inr
          apply List.mem_map.mpr
          exact ⟨x, he.mem_iff.mpr (List.mem_range'_1.mpr (by omega)), hxy⟩
        · obtain ⟨x, hx, hxy⟩ := shift_surjective hc hyq (Or.inr (by omega))
          apply List.mem_append.mpr
          apply Or.inl
          apply List.mem_map.mpr
          exact ⟨x, hs.mem_iff.mpr (List.mem_range.mpr (by omega)), hxy⟩

theorem nonzero_tail_perm {h : Nat} {extra : List Nat}
    (he : (0::extra).Perm (List.range (h+1))) : extra.Perm (List.range' 1 h) := by
  have hr : List.range (h+1) = 0 :: List.range' 1 h := by
    simp [List.range_eq_range', List.range'_succ]
  rw [hr] at he
  simpa only [List.perm_cons] using he

theorem inflate_getD_old {reverse : Bool} {cut h v : Nat} {seed extra : List Nat}
    (hv : v < seed.length) :
    (inflate reverse cut h seed extra).getD v 0 = shift cut h (seed.getD v 0) := by
  unfold inflate
  rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using hv)]
  exact getD_map_valid (shift cut h) hv 0 0

theorem inflate_getD_new {reverse : Bool} {cut h j : Nat} {seed extra : List Nat}
    (hj : j < extra.length) :
    (inflate reverse cut h seed extra).getD (seed.length+j) 0 =
      gap reverse cut h (extra.getD j 0) := by
  unfold inflate
  rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  exact getD_map_valid (gap reverse cut h) hj 0 0

def addedVertex (q v : Nat) : Nat := if v = 0 then 0 else q+v

theorem inflate_getD_added {reverse : Bool} {cut k p l v : Nat}
    {seed extra : List Nat} (hs : Graceful k l seed) (he : Graceful p l (0::extra))
    (hc : seed.getD 0 0 = if reverse then cut+1 else cut) (hv : v ≤ p*l) :
    (inflate reverse cut (p*l) seed extra).getD (addedVertex (k*l) v) 0 =
      gap reverse cut (p*l) ((0::extra).getD v 0) := by
  have hsl := graceful_length hs
  have hel : extra.length = p*l := by
    have := graceful_length he
    simp only [List.length_cons] at this
    omega
  by_cases hz : v = 0
  · subst v
    simp only [addedVertex, if_true, List.getD_cons_zero]
    rw [inflate_getD_old (by omega)]
    exact center_alignment hc
  · have hj : v-1 < extra.length := by omega
    have heq : seed.length + (v-1) = addedVertex (k*l) v := by
      simp only [addedVertex, if_neg hz]
      omega
    have hget : (0::extra).getD v 0 = extra.getD (v-1) 0 := by
      have hv' : v = (v-1)+1 := by omega
      simpa only [← hv'] using
        (List.getD_cons_succ (x := 0) (xs := extra) (n := v-1) (d := 0))
    rw [hget, ← heq]
    exact inflate_getD_new hj

theorem parent_added (k l e : Nat) :
    parent l (k*l+e) = addedVertex (k*l) (parent l e) := by
  have hm : (k*l+e) % l = e % l := by simp [Nat.add_mod]
  unfold parent
  rw [hm]
  split
  · simp [addedVertex]
  · rename_i h
    have he : e ≠ 0 := by intro he; subst e; simp at h
    simp [addedVertex, he]

theorem inflate_edgeDiff_old {reverse : Bool} {cut k p l e : Nat}
    {seed extra : List Nat} (hs : Graceful k l seed) (ha : Alpha k l cut seed)
    (he : e < k*l) :
    edgeDiff l (inflate reverse cut (p*l) seed extra) e = edgeDiff l seed e+p*l := by
  have hsl := graceful_length hs
  have hp := parent_le l e
  unfold edgeDiff
  rw [inflate_getD_old (by omega), inflate_getD_old (by omega)]
  exact shift_cross_difference (ha e (List.mem_range.mpr he))

theorem inflate_edgeDiff_new {reverse : Bool} {cut k p l e : Nat}
    {seed extra : List Nat} (hs : Graceful k l seed) (he : Graceful p l (0::extra))
    (hc : seed.getD 0 0 = if reverse then cut+1 else cut) (hee : e < p*l) :
    edgeDiff l (inflate reverse cut (p*l) seed extra) (k*l+e) =
      edgeDiff l (0::extra) e := by
  have hp : parent l e ≤ p*l := Nat.le_trans (parent_le l e) (by omega)
  have hv : e+1 ≤ p*l := by omega
  have hchild : k*l+e+1 = addedVertex (k*l) (e+1) := by
    simp [addedVertex]
    omega
  unfold edgeDiff
  rw [parent_added, hchild,
      inflate_getD_added hs he hc hp, inflate_getD_added hs he hc hv]
  exact gap_difference (graceful_label_bound he hp) (graceful_label_bound he hv)

theorem inflate_edgeDiffs {reverse : Bool} {cut k p l : Nat}
    {seed extra : List Nat} (hs : Graceful k l seed) (ha : Alpha k l cut seed)
    (he : Graceful p l (0::extra))
    (hc : seed.getD 0 0 = if reverse then cut+1 else cut) :
    edgeDiffs (k+p) l (inflate reverse cut (p*l) seed extra) =
      (edgeDiffs k l seed).map (fun d => d+p*l) ++ edgeDiffs p l (0::extra) := by
  unfold edgeDiffs
  rw [Nat.add_mul, List.range_add, List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro e hee
    exact inflate_edgeDiff_old hs ha (List.mem_range.mp hee)
  · apply List.map_congr_left
    intro e hee
    exact inflate_edgeDiff_new hs he hc (List.mem_range.mp hee)

theorem inflated_differences_perm {q h : Nat} {old added : List Nat}
    (ho : old.Perm (List.range' 1 q)) (ha : added.Perm (List.range' 1 h)) :
    ((old.map (fun d => d+h)) ++ added).Perm (List.range' 1 (q+h)) := by
  have hs : (List.range' 1 q).map (fun d => d+h) = List.range' (h+1) q := by
    simpa [Nat.add_comm] using (List.map_add_range' (a := h) 1 q 1)
  have hp := (ho.map (fun d => d+h)).append ha
  rw [hs] at hp
  apply hp.trans
  apply (List.perm_append_comm).trans
  have hr : List.range' 1 h ++ List.range' (h+1) q = List.range' 1 (q+h) := by
    simpa [Nat.add_comm] using (List.range'_append_1 (s := 1) (m := h) (n := q))
  rw [hr]

/- This is a theorem about the actual numbered spider, not merely label
   intervals.  The added spider is an explicit input with center zero. -/
theorem inflate_graceful {reverse : Bool} {cut k p l : Nat}
    {seed extra : List Nat} (hs : Graceful k l seed) (ha : Alpha k l cut seed)
    (he : Graceful p l (0::extra))
    (hc : seed.getD 0 0 = if reverse then cut+1 else cut) :
    Graceful (k+p) l (inflate reverse cut (p*l) seed extra) := by
  have hcb := graceful_label_bound hs (v := 0) (by omega)
  have hcut : cut ≤ k*l := by cases reverse <;> simp_all <;> omega
  constructor
  · have hp := inflate_vertices_perm (reverse := reverse) hcut hs.1 (nonzero_tail_perm he.1)
    simpa [Nat.add_mul, Nat.add_assoc] using hp
  · rw [inflate_edgeDiffs hs ha he hc]
    simpa [Nat.add_mul] using inflated_differences_perm hs.2 he.2

theorem alpha_attachment {cut k p l : Nat} {seed extra : List Nat}
    (hs : Graceful k l seed) (ha : Alpha k l cut seed)
    (hb : BoundaryCenter cut seed) (he : Graceful p l (0::extra)) :
    ∃ labels, Graceful (k+p) l labels ∧
      ∀ e, e < k*l → edgeDiff l labels e = edgeDiff l seed e + p*l := by
  rcases hb with hb | hb
  · refine ⟨inflate false cut (p*l) seed extra, inflate_graceful hs ha he hb, ?_⟩
    exact fun e hee => inflate_edgeDiff_old hs ha hee
  · refine ⟨inflate true cut (p*l) seed extra, inflate_graceful hs ha he hb, ?_⟩
    exact fun e hee => inflate_edgeDiff_old hs ha hee

theorem alpha_attachment_maximum {cut k p l e : Nat} {seed extra : List Nat}
    (hs : Graceful k l seed) (ha : Alpha k l cut seed)
    (hb : BoundaryCenter cut seed) (he : Graceful p l (0::extra))
    (hee : e < k*l) (hm : edgeDiff l seed e = k*l) : MaximumAt (k+p) l e := by
  obtain ⟨labels, hg, hd⟩ := alpha_attachment hs ha hb he
  refine ⟨labels, hg, ?_⟩
  rw [hd e hee, hm, Nat.add_mul]

end Spider.Extension
