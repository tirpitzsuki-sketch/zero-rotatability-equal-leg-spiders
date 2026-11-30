import Spider.HoleCracked
import Spider.BalancedOps
import Spider.TwoSkips

set_option maxHeartbeats 2000000

namespace Spider.Paths.RightEven

/-- Generic right-band cracked path. The two large labels reserved for the
hole and the terminal vertex are omitted by `skipTwo`. -/
def genericFn (b t : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < 4*b-2 then
    if i%2=0 then skipTwo (6*b+2*t-1) b (b+t) (i/2)
    else if i=4*b-3 then 0 else i/2+1
  else if i < 6*b+2*t-2 then f (6*b+2*t-3-i)+(2*b-1)
  else 5*b+t-2

def genericDiff (b t : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  if e < 4*b-4 then skipTwo (6*b+2*t-2) (2*b-1) (2*(b+t)-1) e
  else if e=4*b-4 then 4*b+2*t-1
  else if e=4*b-3 then 4*b-2
  else if e < 6*b+2*t-3 then pathDelta f (6*b+2*t-4-e)
  else 2*(b+t)

section Generic
variable {b t : Nat} (ht : t+2 ≤ b) (w : BalancedFn (b+t) (b-t-1))
include ht
local notation "N" => b+t
local notation "Q" => 6*b+2*t-1
local notation "P" => 2*b-1
local notation "E" => 5*b+t-2
local notation "F" => genericFn b t w.f
local notation "D" => genericDiff b t w.f

theorem generic_high (j : Nat) (hj : j < P) :
    4*b+2*t-1 ≤ skipTwo Q b N j ∧ skipTwo Q b N j ≤ Q ∧
      skipTwo Q b N j ≠ Q-b ∧ skipTwo Q b N j ≠ E := by
  have hh := skipTwo_bound (top := Q) (a := b) (b := N) (n := P)
    (by omega) (by omega) (by omega) hj
  omega

theorem generic_cases (i : Nat) (hi : i < Q) :
    (i < 4*b-2 ∧ i%2=0 ∧ F i=skipTwo Q b N (i/2) ∧
      4*b+2*t-1 ≤ F i ∧ F i ≤ Q ∧ F i ≠ Q-b ∧ F i ≠ E) ∨
    (i < 4*b-2 ∧ i%2=1 ∧ F i=(if i=4*b-3 then 0 else i/2+1) ∧ F i < P) ∨
    (4*b-2 ≤ i ∧ i < Q-1 ∧ F i=w.f (Q-2-i)+P ∧ P ≤ F i ∧ F i < 4*b+2*t-1) ∨
    (i=Q-1 ∧ F i=E) := by
  by_cases hp : i < 4*b-2
  · by_cases he : i%2=0
    · have hh := generic_high (b := b) (t := t) ht (i/2) (by omega)
      have hf : F i=skipTwo Q b N (i/2) := by simp only [genericFn, if_pos hp, if_pos he]
      exact Or.inl ⟨hp, he, hf, by omega, by omega, by omega, by omega⟩
    · have hf : F i=(if i=4*b-3 then 0 else i/2+1) := by simp only [genericFn, if_pos hp, if_neg he]
      exact Or.inr (Or.inl ⟨hp, by omega, hf, by split at hf <;> omega⟩)
  · by_cases hm : i < Q-1
    · have hi' : Q-2-i=6*b+2*t-3-i := by omega
      have hw := w.vb (Q-2-i) (by omega)
      have hf : F i=w.f (Q-2-i)+P := by
        simp only [genericFn, if_neg hp, if_pos (show i < 6*b+2*t-2 by omega), ←hi']
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, hf, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by simp [genericFn, hp, show ¬i < 6*b+2*t-2 by omega]⟩))

theorem generic_bound (i : Nat) (hi : i < Q) : F i ≤ Q ∧ F i ≠ Q-b := by
  have := generic_cases ht w i hi
  omega

theorem generic_injective (i j : Nat) (hi : i < Q) (hj : j < Q) (heq : F i=F j) : i=j := by
  rcases generic_cases ht w i hi with ⟨hip,hie,hif,hil,hiu,hin,hix⟩ | ⟨hip,hio,hif,hib⟩ |
      ⟨hil,hiu,hif,hib,hit⟩ | ⟨hiend,hif⟩ <;>
    rcases generic_cases ht w j hj with ⟨hjp,hje,hjf,hjl,hju,hjn,hjx⟩ | ⟨hjp,hjo,hjf,hjb⟩ |
      ⟨hjl,hju,hjf,hjb,hjt⟩ | ⟨hjend,hjf⟩ <;> try omega
  · have h := skipTwo_injective (top := Q) (a := b) (b := N) (n := P)
      (by omega) (by omega) (by omega) (by omega : i/2 < P) (by omega : j/2 < P) (by omega)
    omega
  · split at hif <;> split at hjf <;> omega
  · have h := w.vi (Q-2-i) (Q-2-j) (by omega) (by omega) (by omega)
    omega

theorem generic_surjective (y : Nat) (hy : y ≤ Q) (hne : y ≠ Q-b) :
    ∃ i, i < Q ∧ F i=y := by
  by_cases hend : y=E
  · refine ⟨Q-1, by omega, ?_⟩
    simp [genericFn, show ¬Q-1 < 4*b-2 by omega, show ¬Q-1 < 6*b+2*t-2 by omega, hend]
  · by_cases hlo : y < P
    · by_cases hz : y=0
      · refine ⟨4*b-3, by omega, ?_⟩
        simp [genericFn, show 4*b-3 < 4*b-2 by omega,
          show ¬(4*b-3)%2=0 by omega, hz]
      · refine ⟨2*y-1, by omega, ?_⟩
        simp only [genericFn, if_pos (show 2*y-1 < 4*b-2 by omega),
          if_neg (show ¬(2*y-1)%2=0 by omega), if_neg (show ¬2*y-1=4*b-3 by omega)]
        omega
    · by_cases hhi : 4*b+2*t-1 ≤ y
      · obtain ⟨j, hj, hjy⟩ := skipTwo_surjective (top := Q) (a := b) (b := N) (n := P)
          (by omega) (by omega) (by omega) (by omega) hy hne (by omega)
        refine ⟨2*j, by omega, ?_⟩
        simp only [genericFn, if_pos (show 2*j < 4*b-2 by omega), Nat.mul_mod_right, ↓reduceIte,
          show 2*j/2=j by omega, hjy]
      · obtain ⟨j, hj, hjy⟩ := w.vs (y-P) (by omega)
        refine ⟨Q-2-j, by omega, ?_⟩
        simp only [genericFn, if_neg (show ¬Q-2-j < 4*b-2 by omega),
          if_pos (show Q-2-j < 6*b+2*t-2 by omega),
          show 6*b+2*t-3-(Q-2-j)=j by omega, hjy]
        omega

theorem generic_difference (e : Nat) (he : e < Q-1) : pathDelta F e=D e := by
  by_cases hp : e < 4*b-4
  · have h₀ : F e=skipEvenPrefix Q b N e := by
      simp only [genericFn, if_pos (show e < 4*b-2 by omega),
        if_neg (show ¬e=4*b-3 by omega), skipEvenPrefix]
    have h₁ : F (e+1)=skipEvenPrefix Q b N (e+1) := by
      simp only [genericFn, if_pos (show e+1 < 4*b-2 by omega),
        if_neg (show ¬e+1=4*b-3 by omega), skipEvenPrefix]
    have hd := skipEvenPrefix_difference (top := Q) (a := b) (b := N) (n := P) (e := e)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have htop : Q-1=6*b+2*t-2 := by omega
    simp only [pathDelta, h₀, h₁, genericDiff, if_pos hp, ←htop]
    exact hd
  · by_cases h₀ : e=4*b-4
    · subst e
      have hf₀ : F (4*b-4)=4*b+2*t-1 := by
        simp only [genericFn, if_pos (show 4*b-4 < 4*b-2 by omega),
          if_pos (show (4*b-4)%2=0 by omega), show (4*b-4)/2=2*b-2 by omega,
          skipTwo, if_neg (show ¬2*b-2 < b by omega), if_neg (show ¬2*b-2 < N by omega)]
        omega
      have hf₁ : F (4*b-4+1)=0 := by
        have hi : 4*b-4+1=4*b-3 := by omega
        simp only [hi, genericFn, if_pos (show 4*b-3 < 4*b-2 by omega),
          if_neg (show ¬(4*b-3)%2=0 by omega), ↓reduceIte]
      simp only [pathDelta, hf₀, hf₁, genericDiff, Nat.lt_irrefl, ↓reduceIte, adiff, Nat.sub_zero, Nat.zero_sub, Nat.add_zero]
    · by_cases h₁ : e=4*b-3
      · subst e
        have hi : 6*b+2*t-3-(4*b-3+1)=2*(b+t)-1 := by omega
        simp only [pathDelta, genericFn, if_pos (show 4*b-3 < 4*b-2 by omega),
          if_neg (show ¬(4*b-3)%2=0 by omega), ↓reduceIte,
          if_neg (show ¬4*b-3+1 < 4*b-2 by omega),
          if_pos (show 4*b-3+1 < 6*b+2*t-2 by omega), hi, w.last,
          genericDiff, if_neg (show ¬4*b-3 < 4*b-4 by omega),
          if_neg (show ¬4*b-3=4*b-4 by omega), ↓reduceIte]
        unfold adiff
        omega
      · by_cases hm : e < Q-2
        · have hi₀ : 6*b+2*t-3-e=(6*b+2*t-4-e)+1 := by omega
          have hi₁ : 6*b+2*t-3-(e+1)=6*b+2*t-4-e := by omega
          simp only [pathDelta, genericFn, if_neg (show ¬e < 4*b-2 by omega),
            if_neg (show ¬e+1 < 4*b-2 by omega), if_pos (show e < 6*b+2*t-2 by omega),
            if_pos (show e+1 < 6*b+2*t-2 by omega), genericDiff, if_neg hp, if_neg h₀, if_neg h₁,
            if_pos (show e < 6*b+2*t-3 by omega), hi₀, hi₁, adiff_add, adiff_comm]
        · have heq : e=Q-2 := by omega
          subst e
          simp only [pathDelta, genericFn, if_neg (show ¬Q-2 < 4*b-2 by omega),
            if_neg (show ¬Q-2+1 < 4*b-2 by omega), if_pos (show Q-2 < 6*b+2*t-2 by omega),
            if_neg (show ¬Q-2+1 < 6*b+2*t-2 by omega), show 6*b+2*t-3-(Q-2)=0 by omega, w.first,
            genericDiff, if_neg (show ¬Q-2 < 4*b-4 by omega), if_neg (show ¬Q-2=4*b-4 by omega),
            if_neg (show ¬Q-2=4*b-3 by omega), if_neg (show ¬Q-2 < 6*b+2*t-3 by omega)]
          unfold adiff
          omega

theorem generic_prefix_diff (e : Nat) (he : e < 4*b-4) :
    2*N+1 ≤ D e ∧ D e ≤ Q-1 ∧ D e ≠ 4*b+2*t-1 ∧ D e ≠ 4*b-2 := by
  have h := skipTwo_bound (top := Q-1) (a := 2*b-1) (b := 2*N-1) (n := 4*b-4)
    (by omega) (by omega) (by omega) he
  have heq : Q-1=6*b+2*t-2 := by omega
  simp only [genericDiff, if_pos he, ←heq]
  omega

theorem generic_edge_cases (e : Nat) (he : e < Q-1) :
    (e < 4*b-4 ∧ 2*N+1 ≤ D e ∧ D e ≤ Q-1 ∧ D e ≠ 4*b+2*t-1 ∧ D e ≠ 4*b-2) ∨
    (e=4*b-4 ∧ D e=4*b+2*t-1) ∨
    (e=4*b-3 ∧ D e=4*b-2) ∨
    (4*b-2 ≤ e ∧ e < Q-2 ∧ D e=pathDelta w.f (Q-3-e) ∧ 1 ≤ D e ∧ D e < 2*N) ∨
    (e=Q-2 ∧ D e=2*N) := by
  by_cases hp : e < 4*b-4
  · exact Or.inl ⟨hp, generic_prefix_diff ht w e hp⟩
  · by_cases h₀ : e=4*b-4
    · exact Or.inr (Or.inl ⟨h₀, by simp [genericDiff, hp, h₀]⟩)
    · by_cases h₁ : e=4*b-3
      · exact Or.inr (Or.inr (Or.inl ⟨h₁, by simp only [genericDiff, if_neg hp, if_neg h₀, if_pos h₁]⟩))
      · by_cases hm : e < Q-2
        · have hw := w.eb (Q-3-e) (by omega)
          have heq : Q-3-e=6*b+2*t-4-e := by omega
          have hf : D e=pathDelta w.f (Q-3-e) := by
            simp only [genericDiff, if_neg hp, if_neg h₀, if_neg h₁,
              if_pos (show e < 6*b+2*t-3 by omega), ←heq]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hm, hf, by omega, by omega⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,
            by simp [genericDiff, hp, h₀, h₁, show ¬e < 6*b+2*t-3 by omega]⟩)))

theorem generic_eb (e : Nat) (he : e < Q-1) : 1 ≤ D e ∧ D e ≤ Q-1 := by
  have := generic_edge_cases ht w e he
  omega

theorem generic_ei (e d : Nat) (he : e < Q-1) (hd : d < Q-1) (heq : D e=D d) : e=d := by
  rcases generic_edge_cases ht w e he with ⟨hep,hel,heu,hen,hex⟩ | ⟨he₀,hef⟩ | ⟨he₁,hef⟩ |
      ⟨hel,heu,hef,heb,het⟩ | ⟨heend,hef⟩ <;>
    rcases generic_edge_cases ht w d hd with ⟨hdp,hdl,hdu,hdn,hdx⟩ | ⟨hd₀,hdf⟩ | ⟨hd₁,hdf⟩ |
      ⟨hdl,hdu,hdf,hdb,hdt⟩ | ⟨hdend,hdf⟩ <;> try omega
  · simp only [genericDiff, if_pos hep, if_pos hdp] at heq
    exact skipTwo_injective (n := 4*b-4) (by omega) (by omega) (by omega) hep hdp heq
  · have h := w.ei (Q-3-e) (Q-3-d) (by omega) (by omega) (by omega)
    omega

theorem generic_es (y : Nat) (hy₀ : 1 ≤ y) (hy : y ≤ Q-1) : ∃ e, e < Q-1 ∧ D e=y := by
  by_cases hlo : y < 2*N
  · obtain ⟨j, hj, hjy⟩ := w.es y hy₀ hlo
    refine ⟨Q-3-j, by omega, ?_⟩
    simp only [genericDiff, if_neg (show ¬Q-3-j < 4*b-4 by omega),
      if_neg (show ¬Q-3-j=4*b-4 by omega), if_neg (show ¬Q-3-j=4*b-3 by omega),
      if_pos (show Q-3-j < 6*b+2*t-3 by omega),
      show 6*b+2*t-4-(Q-3-j)=j by omega, hjy]
  · by_cases htail : y=2*N
    · refine ⟨Q-2, by omega, ?_⟩
      simp [genericDiff, show ¬Q-2 < 4*b-4 by omega, show ¬Q-2=4*b-4 by omega,
        show ¬Q-2=4*b-3 by omega, show ¬Q-2 < 6*b+2*t-3 by omega, htail]
    · by_cases h₀ : y=4*b+2*t-1
      · exact ⟨4*b-4, by omega, by simp [genericDiff, h₀]⟩
      · by_cases h₁ : y=4*b-2
        · refine ⟨4*b-3, by omega, ?_⟩
          simp [genericDiff, show ¬4*b-3 < 4*b-4 by omega, show ¬4*b-3=4*b-4 by omega, h₁]
        · obtain ⟨e, he, hey⟩ := skipTwo_surjective (top := Q-1) (a := 2*b-1) (b := 2*N-1) (n := 4*b-4)
            (by omega) (by omega) (by omega) (by omega) hy (by omega) (by omega)
          refine ⟨e, by omega, ?_⟩
          have heq : Q-1=6*b+2*t-2 := by omega
          simp only [genericDiff, if_pos he, ←heq, hey]

theorem generic_cross (e : Nat) (he : e < Q-1) :
    Crosses (3*b+t-2) (F e) (F (e+1)) := by
  by_cases hp : e < 4*b-3
  · have hi₀ : e < 4*b-2 := by omega
    have hi₁ : e+1 < 4*b-2 := by omega
    have hg₀ := generic_high (b := b) (t := t) ht (e/2) (by omega)
    have hg₁ := generic_high (b := b) (t := t) ht ((e+1)/2) (by omega)
    simp only [genericFn, if_pos hi₀, if_pos hi₁]
    unfold Crosses
    (repeat' split) <;> omega
  · by_cases hbridge : e=4*b-3
    · subst e
      simp only [genericFn, if_pos (show 4*b-3 < 4*b-2 by omega),
        if_neg (show ¬(4*b-3)%2=0 by omega), ↓reduceIte,
        if_neg (show ¬4*b-3+1 < 4*b-2 by omega), if_pos (show 4*b-3+1 < 6*b+2*t-2 by omega),
        show 6*b+2*t-3-(4*b-3+1)=2*N-1 by omega, w.last]
      unfold Crosses
      omega
    · by_cases hm : e < Q-2
      · have hi : Q-3-e < 2*N-1 := by omega
        have hc := w.cross (Q-3-e) hi
        have h₀ : 6*b+2*t-3-e=(Q-3-e)+1 := by omega
        have h₁ : 6*b+2*t-3-(e+1)=Q-3-e := by omega
        simp only [genericFn, if_neg (show ¬e < 4*b-2 by omega),
          if_neg (show ¬e+1 < 4*b-2 by omega), if_pos (show e < 6*b+2*t-2 by omega),
          if_pos (show e+1 < 6*b+2*t-2 by omega), h₀, h₁]
        unfold Crosses at *
        omega
      · have heq : e=Q-2 := by omega
        subst e
        simp only [genericFn, if_neg (show ¬Q-2 < 4*b-2 by omega),
          if_neg (show ¬Q-2+1 < 4*b-2 by omega), if_pos (show Q-2 < 6*b+2*t-2 by omega),
          if_neg (show ¬Q-2+1 < 6*b+2*t-2 by omega), show 6*b+2*t-3-(Q-2)=0 by omega, w.first]
        unfold Crosses
        omega

theorem generic_cracked : Cracked (3*b+t-1) b 1 F where
  vb := by intro i hi; have h := generic_bound ht w i (by omega); constructor <;> omega
  vi := by intro i j hi hj heq; exact generic_injective ht w i j (by omega) (by omega) heq
  vs := by
    intro y hy hne
    obtain ⟨i, hi, hiy⟩ := generic_surjective ht w y (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    have h := generic_eb ht w e (by omega)
    have hd := generic_difference ht w e (by omega)
    change 1 ≤ pathDelta F e ∧ pathDelta F e ≤ 2*(3*b+t-1)+1-1
    omega
  ei := by
    intro e d he hd heq
    have he' := generic_difference ht w e (by omega)
    have hd' := generic_difference ht w d (by omega)
    change pathDelta F e=pathDelta F d at heq
    exact generic_ei ht w e d (by omega) (by omega) (by omega)
  es := by
    intro y hy₀ hy
    obtain ⟨e, he, hey⟩ := generic_es ht w y hy₀ (by omega)
    refine ⟨e, by omega, ?_⟩
    exact (generic_difference ht w e he).trans hey
  cross := by
    intro e he
    have hc := generic_cross ht w e (by omega)
    have heq : (3*b+t-1)-1=3*b+t-2 := by omega
    simpa only [heq] using hc
  first := by
    change F 0=2*(3*b+t-1)+1
    simp only [genericFn, if_pos (show 0 < 4*b-2 by omega), Nat.zero_mod, ↓reduceIte,
      Nat.zero_div, skipTwo, if_pos (show 0 < b by omega), Nat.sub_zero]
    omega
  last := by
    simp only [genericFn, if_neg (show ¬2*(3*b+t-1)+1-1 < 4*b-2 by omega),
      if_neg (show ¬2*(3*b+t-1)+1-1 < 6*b+2*t-2 by omega)]
    omega

include w in
theorem generic_hole : HasHole (4*b-2+t) (2*b) := by
  have hc := generic_cracked ht w
  have hp := crackedToHole_correct (by omega : 1 ≤ b) (by omega : 1 ≤ 1)
    (by omega : 2*b ≤ (3*b+t-1)+1) hc
  have hm : (3*b+t-1)+b-1=4*b-2+t := by omega
  have hh : 2*b+1-1=2*b := by omega
  exact ⟨_, by simpa only [hm, hh] using hp⟩

end Generic

def skipOne (top a i : Nat) : Nat := if i < a then top-i else top-i-1

theorem skipOne_bound {top a n i : Nat} (ht : n ≤ top) (ha : a ≤ n) (hi : i < n) :
    top-n ≤ skipOne top a i ∧ skipOne top a i ≤ top ∧ skipOne top a i ≠ top-a := by
  unfold skipOne
  split <;> omega

theorem skipOne_injective {top a n i j : Nat} (ht : n ≤ top) (ha : a ≤ n)
    (hi : i < n) (hj : j < n) (he : skipOne top a i=skipOne top a j) : i=j := by
  unfold skipOne at he
  split at he <;> (try split at he) <;> omega

theorem skipOne_surjective {top a n y : Nat} (ht : n ≤ top) (ha : a ≤ n)
    (hy₀ : top-n ≤ y) (hy : y ≤ top) (hne : y ≠ top-a) :
    ∃ i, i < n ∧ skipOne top a i=y := by
  by_cases hhi : top-a < y
  · refine ⟨top-y, by omega, ?_⟩
    unfold skipOne
    split <;> omega
  · refine ⟨top-y-1, by omega, ?_⟩
    unfold skipOne
    split <;> omega

def boundaryFn (b : Nat) (f : Nat → Nat) (i : Nat) : Nat :=
  if i < 4*b-3 then
    if i%2=0 then skipOne (8*b-3) b (i/2) else i/2+1
  else if i < 8*b-5 then f (i-(4*b-3))+(2*b-1)
  else if i=8*b-5 then 0 else 6*b-3

def boundaryDiff (b : Nat) (f : Nat → Nat) (e : Nat) : Nat :=
  if e < 4*b-4 then skipOne (8*b-4) (2*b-1) e
  else if e=4*b-4 then 4*b-1
  else if e < 8*b-6 then pathDelta f (e-(4*b-3))
  else if e=8*b-6 then 4*b-2 else 6*b-3

section Boundary
variable {b : Nat} (hb : 2 ≤ b) (w : BalancedFn (2*b-1) 0)
include hb
local notation "Q" => 8*b-3
local notation "P" => 2*b-1
local notation "E" => 6*b-3
local notation "F" => boundaryFn b w.f
local notation "D" => boundaryDiff b w.f

theorem boundary_high (j : Nat) (hj : j < P) :
    E < skipOne Q b j ∧ skipOne Q b j ≤ Q ∧ skipOne Q b j ≠ Q-b := by
  have h := skipOne_bound (top := Q) (a := b) (n := P) (by omega) (by omega) hj
  omega

theorem boundary_cases (i : Nat) (hi : i < Q) :
    (i < 4*b-3 ∧ i%2=0 ∧ F i=skipOne Q b (i/2) ∧ E < F i ∧ F i ≤ Q ∧ F i ≠ Q-b) ∨
    (i < 4*b-3 ∧ i%2=1 ∧ F i=i/2+1 ∧ 1 ≤ F i ∧ F i < P) ∨
    (4*b-3 ≤ i ∧ i < Q-2 ∧ F i=w.f (i-(4*b-3))+P ∧ P ≤ F i ∧ F i < E) ∨
    (i=Q-2 ∧ F i=0) ∨ (i=Q-1 ∧ F i=E) := by
  by_cases hp : i < 4*b-3
  · by_cases he : i%2=0
    · have hh := boundary_high hb (i/2) (by omega)
      have hf : F i=skipOne Q b (i/2) := by simp only [boundaryFn, if_pos hp, if_pos he]
      exact Or.inl ⟨hp, he, hf, by omega, by omega, by omega⟩
    · have hf : F i=i/2+1 := by simp only [boundaryFn, if_pos hp, if_neg he]
      exact Or.inr (Or.inl ⟨hp, by omega, hf, by omega, by omega⟩)
  · by_cases hm : i < Q-2
    · have hw := w.vb (i-(4*b-3)) (by omega)
      have hf : F i=w.f (i-(4*b-3))+P := by
        simp only [boundaryFn, if_neg hp, if_pos (show i < 8*b-5 by omega)]
      exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, hf, by omega, by omega⟩))
    · by_cases hz : i=Q-2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by
          simp only [boundaryFn, if_neg hp, if_neg (show ¬i < 8*b-5 by omega), if_pos (show i=8*b-5 by omega)]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by
          simp [boundaryFn, hp, show ¬i < 8*b-5 by omega, show ¬i=8*b-5 by omega]⟩)))

theorem boundary_bound (i : Nat) (hi : i < Q) : F i ≤ Q ∧ F i ≠ Q-b := by
  have := boundary_cases hb w i hi
  omega

theorem boundary_injective (i j : Nat) (hi : i < Q) (hj : j < Q) (heq : F i=F j) : i=j := by
  rcases boundary_cases hb w i hi with ⟨hip,hie,hif,hil,hiu,hin⟩ | ⟨hip,hio,hif,hil,hiu⟩ |
      ⟨hil,hiu,hif,hib,hit⟩ | ⟨hiz,hif⟩ | ⟨hiend,hif⟩ <;>
    rcases boundary_cases hb w j hj with ⟨hjp,hje,hjf,hjl,hju,hjn⟩ | ⟨hjp,hjo,hjf,hjl,hju⟩ |
      ⟨hjl,hju,hjf,hjb,hjt⟩ | ⟨hjz,hjf⟩ | ⟨hjend,hjf⟩ <;> try omega
  · have h := skipOne_injective (top := Q) (a := b) (n := P)
      (by omega) (by omega) (by omega : i/2 < P) (by omega : j/2 < P) (by omega)
    omega
  · have h := w.vi (i-(4*b-3)) (j-(4*b-3)) (by omega) (by omega) (by omega)
    omega

theorem boundary_surjective (y : Nat) (hy : y ≤ Q) (hne : y ≠ Q-b) :
    ∃ i, i < Q ∧ F i=y := by
  by_cases hz : y=0
  · refine ⟨Q-2, by omega, ?_⟩
    simp only [boundaryFn, if_neg (show ¬Q-2 < 4*b-3 by omega), if_neg (show ¬Q-2 < 8*b-5 by omega), if_pos (show Q-2=8*b-5 by omega), hz]
  · by_cases hend : y=E
    · refine ⟨Q-1, by omega, ?_⟩
      simp [boundaryFn, show ¬Q-1 < 4*b-3 by omega, show ¬Q-1 < 8*b-5 by omega,
        show ¬Q-1=8*b-5 by omega, hend]
    · by_cases hlo : y < P
      · refine ⟨2*y-1, by omega, ?_⟩
        simp only [boundaryFn, if_pos (show 2*y-1 < 4*b-3 by omega),
          if_neg (show ¬(2*y-1)%2=0 by omega)]
        omega
      · by_cases hhi : E < y
        · obtain ⟨j, hj, hjy⟩ := skipOne_surjective (top := Q) (a := b) (n := P)
            (by omega) (by omega) (by omega) hy hne
          refine ⟨2*j, by omega, ?_⟩
          simp only [boundaryFn, if_pos (show 2*j < 4*b-3 by omega),
            Nat.mul_mod_right, ↓reduceIte, show 2*j/2=j by omega, hjy]
        · obtain ⟨j, hj, hjy⟩ := w.vs (y-P) (by omega)
          refine ⟨4*b-3+j, by omega, ?_⟩
          simp only [boundaryFn, if_neg (show ¬4*b-3+j < 4*b-3 by omega),
            if_pos (show 4*b-3+j < 8*b-5 by omega), Nat.add_sub_cancel_left, hjy]
          omega

theorem boundary_difference (e : Nat) (he : e < Q-1) : pathDelta F e=D e := by
  by_cases hp : e < 4*b-4
  · simp only [pathDelta, boundaryFn, if_pos (show e < 4*b-3 by omega),
      if_pos (show e+1 < 4*b-3 by omega), boundaryDiff, if_pos hp]
    unfold skipOne adiff
    (repeat' split) <;> omega
  · by_cases hbridge : e=4*b-4
    · subst e
      have hf₀ : F (4*b-4)=6*b-2 := by
        simp only [boundaryFn, if_pos (show 4*b-4 < 4*b-3 by omega),
          if_pos (show (4*b-4)%2=0 by omega), show (4*b-4)/2=2*b-2 by omega,
          skipOne, if_neg (show ¬2*b-2 < b by omega)]
        omega
      have hf₁ : F (4*b-4+1)=P := by
        simp only [boundaryFn, if_neg (show ¬4*b-4+1 < 4*b-3 by omega),
          if_pos (show 4*b-4+1 < 8*b-5 by omega), show 4*b-4+1-(4*b-3)=0 by omega,
          w.first, Nat.zero_add]
      simp only [pathDelta, hf₀, hf₁, boundaryDiff, Nat.lt_irrefl, ↓reduceIte]
      unfold adiff
      omega
    · by_cases hm : e < Q-3
      · have hi : e+1-(4*b-3)=e-(4*b-3)+1 := by omega
        simp only [pathDelta, boundaryFn, if_neg (show ¬e < 4*b-3 by omega),
          if_neg (show ¬e+1 < 4*b-3 by omega), if_pos (show e < 8*b-5 by omega),
          if_pos (show e+1 < 8*b-5 by omega), boundaryDiff, if_neg hp, if_neg hbridge,
          if_pos (show e < 8*b-6 by omega), hi, adiff_add]
      · by_cases hzero : e=Q-3
        · subst e
          have hlast : w.f (2*P-1)=P := by simpa using w.last
          simp only [pathDelta, boundaryFn, if_neg (show ¬Q-3 < 4*b-3 by omega),
            if_neg (show ¬Q-3+1 < 4*b-3 by omega), if_pos (show Q-3 < 8*b-5 by omega),
            if_neg (show ¬Q-3+1 < 8*b-5 by omega), if_pos (show Q-3+1=8*b-5 by omega),
            show Q-3-(4*b-3)=2*P-1 by omega, hlast, boundaryDiff,
            if_neg (show ¬Q-3 < 4*b-4 by omega), if_neg (show ¬Q-3=4*b-4 by omega),
            if_neg (show ¬Q-3 < 8*b-6 by omega), if_pos (show Q-3=8*b-6 by omega)]
          unfold adiff
          omega
        · have heq : e=Q-2 := by omega
          subst e
          simp only [pathDelta, boundaryFn, if_neg (show ¬Q-2 < 4*b-3 by omega),
            if_neg (show ¬Q-2+1 < 4*b-3 by omega), if_neg (show ¬Q-2 < 8*b-5 by omega),
            if_neg (show ¬Q-2+1 < 8*b-5 by omega), if_pos (show Q-2=8*b-5 by omega),
            if_neg (show ¬Q-2+1=8*b-5 by omega), boundaryDiff,
            if_neg (show ¬Q-2 < 4*b-4 by omega), if_neg (show ¬Q-2=4*b-4 by omega),
            if_neg (show ¬Q-2 < 8*b-6 by omega), if_neg (show ¬Q-2=8*b-6 by omega), adiff]
          omega

theorem boundary_prefix_diff (e : Nat) (he : e < 4*b-4) :
    4*b ≤ D e ∧ D e ≤ Q-1 ∧ D e ≠ E := by
  have h := skipOne_bound (top := Q-1) (a := 2*b-1) (n := 4*b-4)
    (by omega) (by omega) he
  have htop : Q-1=8*b-4 := by omega
  simp only [boundaryDiff, if_pos he, ←htop]
  omega

theorem boundary_edge_cases (e : Nat) (he : e < Q-1) :
    (e < 4*b-4 ∧ 4*b ≤ D e ∧ D e ≤ Q-1 ∧ D e ≠ E) ∨
    (e=4*b-4 ∧ D e=4*b-1) ∨
    (4*b-3 ≤ e ∧ e < Q-3 ∧ D e=pathDelta w.f (e-(4*b-3)) ∧ 1 ≤ D e ∧ D e < 2*P) ∨
    (e=Q-3 ∧ D e=4*b-2) ∨ (e=Q-2 ∧ D e=E) := by
  by_cases hp : e < 4*b-4
  · exact Or.inl ⟨hp, boundary_prefix_diff hb w e hp⟩
  · by_cases hbr : e=4*b-4
    · exact Or.inr (Or.inl ⟨hbr, by simp only [boundaryDiff, if_neg hp, if_pos hbr]⟩)
    · by_cases hm : e < Q-3
      · have hw := w.eb (e-(4*b-3)) (by omega)
        have hf : D e=pathDelta w.f (e-(4*b-3)) := by
          simp only [boundaryDiff, if_neg hp, if_neg hbr, if_pos (show e < 8*b-6 by omega)]
        exact Or.inr (Or.inr (Or.inl ⟨by omega, hm, hf, by omega, by omega⟩))
      · by_cases hz : e=Q-3
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hz, by
            simp only [boundaryDiff, if_neg hp, if_neg hbr, if_neg (show ¬e < 8*b-6 by omega),
              if_pos (show e=8*b-6 by omega)]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by
            simp only [boundaryDiff, if_neg hp, if_neg hbr, if_neg (show ¬e < 8*b-6 by omega),
              if_neg (show ¬e=8*b-6 by omega)]⟩)))

theorem boundary_eb (e : Nat) (he : e < Q-1) : 1 ≤ D e ∧ D e ≤ Q-1 := by
  have := boundary_edge_cases hb w e he
  omega

theorem boundary_ei (e d : Nat) (he : e < Q-1) (hd : d < Q-1) (heq : D e=D d) : e=d := by
  rcases boundary_edge_cases hb w e he with ⟨hep,hel,heu,hen⟩ | ⟨he₀,hef⟩ |
      ⟨hel,heu,hef,heb,het⟩ | ⟨hez,hef⟩ | ⟨heend,hef⟩ <;>
    rcases boundary_edge_cases hb w d hd with ⟨hdp,hdl,hdu,hdn⟩ | ⟨hd₀,hdf⟩ |
      ⟨hdl,hdu,hdf,hdb,hdt⟩ | ⟨hdz,hdf⟩ | ⟨hdend,hdf⟩ <;> try omega
  · simp only [boundaryDiff, if_pos hep, if_pos hdp] at heq
    exact skipOne_injective (n := 4*b-4) (by omega) (by omega) hep hdp heq
  · have h := w.ei (e-(4*b-3)) (d-(4*b-3)) (by omega) (by omega) (by omega)
    omega

theorem boundary_es (y : Nat) (hy₀ : 1 ≤ y) (hy : y ≤ Q-1) : ∃ e, e < Q-1 ∧ D e=y := by
  by_cases hlo : y < 2*P
  · obtain ⟨j, hj, hjy⟩ := w.es y hy₀ hlo
    refine ⟨4*b-3+j, by omega, ?_⟩
    simp only [boundaryDiff, if_neg (show ¬4*b-3+j < 4*b-4 by omega),
      if_neg (show ¬4*b-3+j=4*b-4 by omega), if_pos (show 4*b-3+j < 8*b-6 by omega),
      Nat.add_sub_cancel_left, hjy]
  · by_cases hz : y=4*b-2
    · refine ⟨Q-3, by omega, ?_⟩
      simp only [boundaryDiff, if_neg (show ¬Q-3 < 4*b-4 by omega),
        if_neg (show ¬Q-3=4*b-4 by omega), if_neg (show ¬Q-3 < 8*b-6 by omega),
        if_pos (show Q-3=8*b-6 by omega), hz]
    · by_cases hbr : y=4*b-1
      · exact ⟨4*b-4, by omega, by simp [boundaryDiff, hbr]⟩
      · by_cases hend : y=E
        · refine ⟨Q-2, by omega, ?_⟩
          simp only [boundaryDiff, if_neg (show ¬Q-2 < 4*b-4 by omega),
            if_neg (show ¬Q-2=4*b-4 by omega), if_neg (show ¬Q-2 < 8*b-6 by omega),
            if_neg (show ¬Q-2=8*b-6 by omega), hend]
        · obtain ⟨e, he, hey⟩ := skipOne_surjective (top := Q-1) (a := 2*b-1) (n := 4*b-4)
            (by omega) (by omega) (by omega) hy (by omega)
          refine ⟨e, by omega, ?_⟩
          have htop : Q-1=8*b-4 := by omega
          simp only [boundaryDiff, if_pos he, ←htop, hey]

theorem boundary_cross (e : Nat) (he : e < Q-1) : Crosses (4*b-3) (F e) (F (e+1)) := by
  by_cases hp : e < 4*b-4
  · have hg₀ := boundary_high hb (e/2) (by omega)
    have hg₁ := boundary_high hb ((e+1)/2) (by omega)
    simp only [boundaryFn, if_pos (show e < 4*b-3 by omega), if_pos (show e+1 < 4*b-3 by omega)]
    unfold Crosses
    (repeat' split) <;> omega
  · by_cases hbr : e=4*b-4
    · subst e
      simp only [boundaryFn, if_pos (show 4*b-4 < 4*b-3 by omega),
        if_pos (show (4*b-4)%2=0 by omega), show (4*b-4)/2=2*b-2 by omega,
        if_neg (show ¬4*b-4+1 < 4*b-3 by omega), if_pos (show 4*b-4+1 < 8*b-5 by omega),
        show 4*b-4+1-(4*b-3)=0 by omega, w.first, Nat.zero_add]
      have hg := boundary_high hb (2*b-2) (by omega)
      unfold Crosses
      omega
    · by_cases hm : e < Q-3
      · have hc := w.cross (e-(4*b-3)) (by omega)
        simp only [boundaryFn, if_neg (show ¬e < 4*b-3 by omega),
          if_neg (show ¬e+1 < 4*b-3 by omega), if_pos (show e < 8*b-5 by omega),
          if_pos (show e+1 < 8*b-5 by omega), show e+1-(4*b-3)=e-(4*b-3)+1 by omega]
        unfold Crosses at *
        omega
      · by_cases hz : e=Q-3
        · subst e
          have hlast : w.f (2*P-1)=P := by simpa using w.last
          simp only [boundaryFn, if_neg (show ¬Q-3 < 4*b-3 by omega),
            if_neg (show ¬Q-3+1 < 4*b-3 by omega), if_pos (show Q-3 < 8*b-5 by omega),
            if_neg (show ¬Q-3+1 < 8*b-5 by omega), if_pos (show Q-3+1=8*b-5 by omega),
            show Q-3-(4*b-3)=2*P-1 by omega, hlast]
          unfold Crosses
          omega
        · have heq : e=Q-2 := by omega
          subst e
          simp only [boundaryFn, if_neg (show ¬Q-2 < 4*b-3 by omega),
            if_neg (show ¬Q-2+1 < 4*b-3 by omega), if_neg (show ¬Q-2 < 8*b-5 by omega),
            if_neg (show ¬Q-2+1 < 8*b-5 by omega), if_pos (show Q-2=8*b-5 by omega),
            if_neg (show ¬Q-2+1=8*b-5 by omega)]
          unfold Crosses
          omega

theorem boundary_cracked : Cracked (4*b-2) b 1 F where
  vb := by intro i hi; have h := boundary_bound hb w i (by omega); constructor <;> omega
  vi := by intro i j hi hj heq; exact boundary_injective hb w i j (by omega) (by omega) heq
  vs := by
    intro y hy hne
    obtain ⟨i, hi, hiy⟩ := boundary_surjective hb w y (by omega) (by omega)
    exact ⟨i, by omega, hiy⟩
  eb := by
    intro e he
    have h := boundary_eb hb w e (by omega)
    have hd := boundary_difference hb w e (by omega)
    change 1 ≤ pathDelta F e ∧ pathDelta F e ≤ 2*(4*b-2)+1-1
    omega
  ei := by
    intro e d he hd heq
    have he' := boundary_difference hb w e (by omega)
    have hd' := boundary_difference hb w d (by omega)
    change pathDelta F e=pathDelta F d at heq
    exact boundary_ei hb w e d (by omega) (by omega) (by omega)
  es := by
    intro y hy₀ hy
    obtain ⟨e, he, hey⟩ := boundary_es hb w y hy₀ (by omega)
    refine ⟨e, by omega, ?_⟩
    exact (boundary_difference hb w e he).trans hey
  cross := by
    intro e he
    have hc := boundary_cross hb w e (by omega)
    have heq : (4*b-2)-1=4*b-3 := by omega
    simpa only [heq] using hc
  first := by
    change F 0=2*(4*b-2)+1
    simp only [boundaryFn, if_pos (show 0 < 4*b-3 by omega), Nat.zero_mod, ↓reduceIte,
      Nat.zero_div, skipOne, if_pos (show 0 < b by omega), Nat.sub_zero]
    omega
  last := by
    simp only [boundaryFn, if_neg (show ¬2*(4*b-2)+1-1 < 4*b-3 by omega),
      if_neg (show ¬2*(4*b-2)+1-1 < 8*b-5 by omega),
      if_neg (show ¬2*(4*b-2)+1-1=8*b-5 by omega)]
    omega

include w in
theorem boundary_hole : HasHole (5*b-3) (2*b) := by
  have hc := boundary_cracked hb w
  have hp := crackedToHole_correct (by omega : 1 ≤ b) (by omega : 1 ≤ 1)
    (by omega : 2*b ≤ (4*b-2)+1) hc
  have hm : (4*b-2)+b-1=5*b-3 := by omega
  have hh : 2*b+1-1=2*b := by omega
  exact ⟨_, by simpa only [hm, hh] using hp⟩

end Boundary

theorem hasHole_right_even (b t : Nat) (hb : 2 ≤ b) (ht : t < b) :
    HasHole (4*b-2+t) (2*b) := by
  by_cases hgeneric : t+2 ≤ b
  · obtain ⟨w⟩ := hasBalancedFn (b+t) (b-t-1) (by omega) (by omega)
    exact generic_hole hgeneric w
  · obtain ⟨w⟩ := hasBalancedFn (2*b-1) 0 (by omega) (by omega)
    have hh := boundary_hole hb w
    have hm : 5*b-3=4*b-2+t := by omega
    simpa only [hm] using hh

end Spider.Paths.RightEven
