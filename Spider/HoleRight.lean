import Spider.HoleCracked
import Spider.OddPaths
import Spider.PathReverse

set_option maxHeartbeats 1500000

namespace Spider.Paths.HoleRight

def oddHigh (b t j : Nat) : Nat :=
  if j=2*b-1 then 6*b+2*t+2
  else 6*b+2*t+1-j-(if b-1≤j then 1 else 0)-(if b+t-1≤j then 1 else 0)

theorem oddHigh_shape {b t j : Nat} (ht : t<b) (hj : j<2*b) :
    4*b+2*t+1≤oddHigh b t j ∧ oddHigh b t j≤6*b+2*t+2 ∧
      oddHigh b t j≠5*b+2*t+2 ∧ oddHigh b t j≠5*b+t+1 := by
  unfold oddHigh
  (repeat' split) <;> omega

theorem oddHigh_injective {b t i j : Nat} (ht : t<b) (hi : i<2*b) (hj : j<2*b)
    (heq : oddHigh b t i=oddHigh b t j) : i=j := by
  unfold oddHigh at heq
  (repeat' split at heq) <;> omega

theorem oddHigh_surjective {b t y : Nat} (ht : t<b)
    (hy₀ : 4*b+2*t+1≤y) (hy : y≤6*b+2*t+2)
    (hno : y≠5*b+2*t+2) (hend : y≠5*b+t+1) :
    ∃ j,j<2*b ∧ oddHigh b t j=y := by
  by_cases htop : y=6*b+2*t+2
  · refine ⟨2*b-1,by omega,?_⟩
    simp [oddHigh,htop]
  by_cases hhi : 5*b+2*t+2<y
  · refine ⟨6*b+2*t+1-y,by omega,?_⟩
    unfold oddHigh
    (repeat' split) <;> omega
  by_cases hmid : 5*b+t+1<y
  · refine ⟨6*b+2*t-y,by omega,?_⟩
    unfold oddHigh
    (repeat' split) <;> omega
  · refine ⟨6*b+2*t-1-y,by omega,?_⟩
    unfold oddHigh
    (repeat' split) <;> omega

def oddFn (b t : Nat) (xs : List Nat) (i : Nat) : Nat :=
  if i<4*b then if i%2=0 then i/2 else oddHigh b t (i/2)
  else if i<6*b+2*t+1 then xs.getD (i-4*b) 0+2*b else 5*b+t+1

def oddDiff (b t : Nat) (xs : List Nat) (e : Nat) : Nat :=
  if e<4*b-2 then
    6*b+2*t+1-e-(if 2*b-2≤e then 1 else 0)-(if 2*b+2*t-2≤e then 1 else 0)
  else if e=4*b-2 then 4*b+2*t+3
  else if e=4*b-1 then 4*b+2
  else if e<6*b+2*t then edgeDiff (2*(b+t)) xs (e-4*b)
  else 2*b+2*t+1

section Odd
variable {b t : Nat} {xs : List Nat} (ht : t<b) (ho : Odd (b+t) (2*t) xs)
local notation "Q" => 6*b+2*t+2
local notation "F" => oddFn b t xs
local notation "D" => oddDiff b t xs
include ht ho

theorem odd_cases {i : Nat} (hi : i<Q) :
    (i<4*b ∧ i%2=0 ∧ F i=i/2 ∧ F i<2*b) ∨
    (i<4*b ∧ i%2=1 ∧ F i=oddHigh b t (i/2) ∧
      4*b+2*t+1≤F i ∧ F i≤Q ∧ F i≠5*b+2*t+2 ∧ F i≠5*b+t+1) ∨
    (4*b≤i ∧ i<Q-1 ∧ F i=xs.getD (i-4*b) 0+2*b ∧ 2*b≤F i ∧ F i≤4*b+2*t) ∨
    (i=Q-1 ∧ F i=5*b+t+1) := by
  by_cases hp : i<4*b
  · by_cases hpar : i%2=0
    · exact Or.inl ⟨hp,hpar,by simp [oddFn,hp,hpar],by simp [oddFn,hp,hpar]; omega⟩
    · have hs := oddHigh_shape ht (j := i/2) (by omega)
      have hf : F i=oddHigh b t (i/2) := by simp [oddFn,hp,hpar]
      exact Or.inr (Or.inl ⟨hp,by omega,hf,by omega,by omega,by omega,by omega⟩)
  · by_cases hm : i<Q-1
    · have hb := graceful_label_bound ho.1 (v := i-4*b) (by omega)
      have hf : F i=xs.getD (i-4*b) 0+2*b := by simp [oddFn,hp,show i<6*b+2*t+1 by omega]
      exact Or.inr (Or.inr (Or.inl ⟨by omega,hm,hf,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega,by simp [oddFn,hp,show ¬i<6*b+2*t+1 by omega]⟩))

theorem odd_bound {i : Nat} (hi : i<Q) : F i≤Q ∧ F i≠Q-b := by
  have hs := odd_cases ht ho hi
  omega

theorem odd_injective {i j : Nat} (hi : i<Q) (hj : j<Q) (heq : F i=F j) : i=j := by
  rcases odd_cases ht ho hi with ⟨hip,hie,hif,hib⟩ | ⟨hip,hio,hif,hil,hiu,hin,hix⟩ |
      ⟨hil,hiu,hif,hib,hit⟩ | ⟨hiend,hif⟩ <;>
    rcases odd_cases ht ho hj with ⟨hjp,hje,hjf,hjb⟩ | ⟨hjp,hjo,hjf,hjl,hju,hjn,hjx⟩ |
      ⟨hjl,hju,hjf,hjb,hjt⟩ | ⟨hjend,hjf⟩ <;> try omega
  · have hh := oddHigh_injective ht (i := i/2) (j := j/2) (by omega) (by omega) (by omega)
    omega
  · have hh := graceful_label_injective ho.1 (i := i-4*b) (j := j-4*b)
      (by omega) (by omega) (by omega)
    omega

theorem odd_surjective {y : Nat} (hy : y≤Q) (hne : y≠Q-b) : ∃ i,i<Q ∧ F i=y := by
  by_cases hend : y=5*b+t+1
  · refine ⟨Q-1,by omega,?_⟩
    simp only [oddFn,if_neg (show ¬Q-1<4*b by omega),
      if_neg (show ¬Q-1<6*b+2*t+1 by omega),hend]
  by_cases hlo : y<2*b
  · refine ⟨2*y,by omega,?_⟩
    simp [oddFn,show 2*y<4*b by omega]
  by_cases hhi : 4*b+2*t<y
  · obtain ⟨j,hj,hjy⟩ := oddHigh_surjective ht (by omega) hy (by omega) hend
    refine ⟨2*j+1,by omega,?_⟩
    simp only [oddFn,if_pos (show 2*j+1<4*b by omega),
      if_neg (show ¬(2*j+1)%2=0 by omega),show (2*j+1)/2=j by omega,hjy]
  · obtain ⟨i,hi,hiy⟩ := graceful_label_coverage ho.1 (x := y-2*b) (by omega)
    refine ⟨4*b+i,by omega,?_⟩
    simp only [oddFn,if_neg (show ¬4*b+i<4*b by omega),
      if_pos (show 4*b+i<6*b+2*t+1 by omega),Nat.add_sub_cancel_left,hiy]
    omega

theorem odd_difference {e : Nat} (he : e<Q-1) : adiff (F e) (F (e+1))=D e := by
  by_cases hp : e<4*b-2
  · simp only [oddFn,if_pos (show e<4*b by omega),if_pos (show e+1<4*b by omega),
      oddDiff,if_pos hp]
    by_cases hpar : e%2=0
    · simp only [if_pos hpar,if_neg (show ¬(e+1)%2=0 by omega),oddHigh,
        if_neg (show ¬(e+1)/2=2*b-1 by omega)]
      unfold adiff
      (repeat' split) <;> omega
    · simp only [if_neg hpar,if_pos (show (e+1)%2=0 by omega),oddHigh,
        if_neg (show ¬e/2=2*b-1 by omega)]
      unfold adiff
      (repeat' split) <;> omega
  by_cases hbridge : e=4*b-2
  · subst e
    have h0 : F (4*b-2)=2*b-1 := by
      simp only [oddFn,if_pos (show 4*b-2<4*b by omega),
        if_pos (show (4*b-2)%2=0 by omega)]
      omega
    have h1 : F (4*b-2+1)=Q := by
      simp only [oddFn,if_pos (show 4*b-2+1<4*b by omega),
        if_neg (show ¬(4*b-2+1)%2=0 by omega),
        show (4*b-2+1)/2=2*b-1 by omega,oddHigh,if_true]
    rw [h0,h1]
    simp only [oddDiff,Nat.lt_irrefl,if_false,if_true]
    unfold adiff
    omega
  by_cases hjoin : e=4*b-1
  · subst e
    have hfirst : xs.getD 0 0=2*t := ho.2.2.1
    simp only [oddFn,if_pos (show 4*b-1<4*b by omega),
      if_neg (show ¬(4*b-1)%2=0 by omega),show (4*b-1)/2=2*b-1 by omega,
      oddHigh,if_true,show 4*b-1+1=4*b by omega,Nat.lt_irrefl,if_false,
      if_pos (show 4*b<6*b+2*t+1 by omega),Nat.sub_self,hfirst,
      oddDiff,if_neg (show ¬4*b-1<4*b-2 by omega),
      if_neg (show ¬4*b-1=4*b-2 by omega),if_true]
    unfold adiff
    omega
  by_cases htail : e<Q-2
  · have hi : e-4*b<2*(b+t) := by omega
    simp only [oddFn,if_neg (show ¬e<4*b by omega),
      if_neg (show ¬e+1<4*b by omega),if_pos (show e<6*b+2*t+1 by omega),
      if_pos (show e+1<6*b+2*t+1 by omega),oddDiff,if_neg hp,if_neg hbridge,if_neg hjoin,
      if_pos (show e<6*b+2*t by omega),show e+1-4*b=e-4*b+1 by omega]
    rw [path_edge xs hi]
    exact adiff_add _ _ _
  · have helast : e=Q-2 := by omega
    subst e
    have hlast : xs.getD (2*(b+t)) 0=b+t-2*t := ho.2.2.2
    simp only [oddFn,if_neg (show ¬Q-2<4*b by omega),
      if_neg (show ¬Q-2+1<4*b by omega),if_pos (show Q-2<6*b+2*t+1 by omega),
      if_neg (show ¬Q-2+1<6*b+2*t+1 by omega),show Q-2-4*b=2*(b+t) by omega,hlast,
      oddDiff,if_neg (show ¬Q-2<4*b-2 by omega),if_neg (show ¬Q-2=4*b-2 by omega),
      if_neg (show ¬Q-2=4*b-1 by omega),if_neg (show ¬Q-2<6*b+2*t by omega)]
    unfold adiff
    omega

theorem odd_prefix_diff {e : Nat} (he : e<4*b-2) :
    2*b+2*t+2≤D e ∧ D e<Q ∧ D e≠4*b+2 ∧ D e≠4*b+2*t+3 := by
  simp only [oddDiff,if_pos he]
  (repeat' split) <;> omega

theorem odd_diff_bound {e : Nat} (he : e<Q-1) : 1≤D e ∧ D e≤Q-1 := by
  by_cases hp : e<4*b-2
  · have h := odd_prefix_diff ht ho hp
    omega
  by_cases htail : 4*b≤e ∧ e<Q-2
  · have h := graceful_edge_bound ho.1 (e := e-4*b) (by omega)
    simp only [oddDiff,if_neg hp,if_neg (show ¬e=4*b-2 by omega),
      if_neg (show ¬e=4*b-1 by omega),if_pos (show e<6*b+2*t by omega)]
    omega
  · unfold oddDiff
    (repeat' split) <;> omega

theorem odd_diff_cases {e : Nat} (he : e<Q-1) :
    (e<4*b-2 ∧ 2*b+2*t+2≤D e ∧ D e<Q ∧ D e≠4*b+2 ∧ D e≠4*b+2*t+3) ∨
    (e=4*b-2 ∧ D e=4*b+2*t+3) ∨
    (e=4*b-1 ∧ D e=4*b+2) ∨
    (4*b≤e ∧ e<Q-2 ∧ D e=edgeDiff (2*(b+t)) xs (e-4*b) ∧ 1≤D e ∧ D e≤2*(b+t)) ∨
    (e=Q-2 ∧ D e=2*b+2*t+1) := by
  by_cases hp : e<4*b-2
  · exact Or.inl ⟨hp,odd_prefix_diff ht ho hp⟩
  by_cases hb : e=4*b-2
  · exact Or.inr (Or.inl ⟨hb,by simp only [oddDiff,if_neg hp,if_pos hb]⟩)
  by_cases hj : e=4*b-1
  · exact Or.inr (Or.inr (Or.inl ⟨hj,by simp only [oddDiff,if_neg hp,if_neg hb,if_pos hj]⟩))
  by_cases htail : e<Q-2
  · have hg := graceful_edge_bound ho.1 (e := e-4*b) (by omega)
    have hf : D e=edgeDiff (2*(b+t)) xs (e-4*b) := by
      simp only [oddDiff,if_neg hp,if_neg hb,if_neg hj,if_pos (show e<6*b+2*t by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,htail,hf,by omega,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by
      simp only [oddDiff,if_neg hp,if_neg hb,if_neg hj,if_neg (show ¬e<6*b+2*t by omega)]⟩)))

theorem odd_diff_injective {e d : Nat} (he : e<Q-1) (hd : d<Q-1) (heq : D e=D d) : e=d := by
  rcases odd_diff_cases ht ho he with ⟨hep,hel,heu,hen,hem⟩ | ⟨heb,hef⟩ | ⟨hej,hef⟩ |
      ⟨het,hex,hef,hel,heu⟩ | ⟨hey,hef⟩ <;>
    rcases odd_diff_cases ht ho hd with ⟨hdp,hdl,hdu,hdn,hdm⟩ | ⟨hdb,hdf⟩ | ⟨hdj,hdf⟩ |
      ⟨hdt,hdx,hdf,hdl,hdu⟩ | ⟨hdy,hdf⟩ <;> try omega
  · simp only [oddDiff,if_pos hep,if_pos hdp] at heq
    (repeat' split at heq) <;> omega
  · have hh := graceful_edge_injective ho.1 (e := e-4*b) (d := d-4*b)
      (by omega) (by omega) (by omega)
    omega

theorem odd_diff_surjective {y : Nat} (hy₀ : 1≤y) (hy : y≤Q-1) : ∃ e,e<Q-1 ∧ D e=y := by
  by_cases hlo : y≤2*(b+t)
  · obtain ⟨e,he,hey⟩ := graceful_edges_coverage ho.1 hy₀ (by omega)
    refine ⟨4*b+e,by omega,?_⟩
    simp only [oddDiff,if_neg (show ¬4*b+e<4*b-2 by omega),
      if_neg (show ¬4*b+e=4*b-2 by omega),if_neg (show ¬4*b+e=4*b-1 by omega),
      if_pos (show 4*b+e<6*b+2*t by omega),Nat.add_sub_cancel_left,hey]
  by_cases hlast : y=2*b+2*t+1
  · refine ⟨Q-2,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega
  by_cases hbridge : y=4*b+2*t+3
  · refine ⟨4*b-2,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega
  by_cases hjoin : y=4*b+2
  · refine ⟨4*b-1,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega
  by_cases hhi : 4*b+2*t+3<y
  · refine ⟨6*b+2*t+1-y,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega
  by_cases hmid : 4*b+2<y
  · refine ⟨6*b+2*t-y,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega
  · refine ⟨6*b+2*t-1-y,by omega,?_⟩
    unfold oddDiff
    (repeat' split) <;> omega

theorem odd_crosses {e : Nat} (he : e<Q-1) : Crosses (3*b+t) (F e) (F (e+1)) := by
  by_cases hp : e<4*b-1
  · have h0 := oddHigh_shape ht (j := e/2) (by omega)
    have h1 := oddHigh_shape ht (j := (e+1)/2) (by omega)
    simp only [oddFn,if_pos (show e<4*b by omega),if_pos (show e+1<4*b by omega)]
    unfold Crosses
    (repeat' split) <;> omega
  by_cases hjoin : e=4*b-1
  · subst e
    have hfirst : xs.getD 0 0=2*t := ho.2.2.1
    have hs := oddHigh_shape ht (j := (4*b-1)/2) (by omega)
    simp only [oddFn,if_pos (show 4*b-1<4*b by omega),
      if_neg (show ¬(4*b-1)%2=0 by omega),show 4*b-1+1=4*b by omega,
      Nat.lt_irrefl,if_false,if_pos (show 4*b<6*b+2*t+1 by omega),Nat.sub_self,hfirst]
    unfold Crosses
    omega
  by_cases htail : e<Q-2
  · have hc := ho.2.1 (e-4*b) (List.mem_range.mpr (by omega))
    rw [path_parent (show e-4*b<2*(b+t) by omega)] at hc
    simp only [oddFn,if_neg (show ¬e<4*b by omega),if_neg (show ¬e+1<4*b by omega),
      if_pos (show e<6*b+2*t+1 by omega),if_pos (show e+1<6*b+2*t+1 by omega),
      show e+1-4*b=e-4*b+1 by omega]
    unfold Crosses at *
    omega
  · have hlast : xs.getD (2*(b+t)) 0=b+t-2*t := ho.2.2.2
    simp only [oddFn,if_neg (show ¬e<4*b by omega),if_neg (show ¬e+1<4*b by omega),
      if_pos (show e<6*b+2*t+1 by omega),if_neg (show ¬e+1<6*b+2*t+1 by omega),
      show e-4*b=2*(b+t) by omega,hlast]
    unfold Crosses
    omega

theorem odd_cracked : Cracked (3*b+t+1) b 0 F := by
  have hq : 2*(3*b+t+1)+0=Q := by omega
  have hr : 3*b+t+1-1=3*b+t := by omega
  constructor
  · intro i hi
    simpa only [hq] using odd_bound ht ho (i := i) (by omega)
  · intro i j hi hj heq
    exact odd_injective ht ho (by omega) (by omega) heq
  · intro y hy hne
    obtain ⟨i,hi,hiy⟩ := odd_surjective ht ho (by omega : y≤Q) (by omega)
    exact ⟨i,by omega,hiy⟩
  · intro e he
    rw [odd_difference ht ho (by omega)]
    have h := odd_diff_bound ht ho (e := e) (by omega)
    omega
  · intro e d he hd heq
    rw [odd_difference ht ho (by omega),odd_difference ht ho (by omega)] at heq
    exact odd_diff_injective ht ho (by omega) (by omega) heq
  · intro y hy₀ hy
    obtain ⟨e,he,hey⟩ := odd_diff_surjective ht ho hy₀ (by omega : y≤Q-1)
    exact ⟨e,by omega,(odd_difference ht ho he).trans hey⟩
  · intro e he
    rw [hr]
    exact odd_crosses ht ho (by omega)
  · simp [oddFn,show 0<4*b by omega]
  · simp only [oddFn,if_neg (show ¬2*(3*b+t+1)+0-1<4*b by omega),
      if_neg (show ¬2*(3*b+t+1)+0-1<6*b+2*t+1 by omega)]
    omega

end Odd

theorem hasHole_right_odd_regular (b t : Nat) (ht : t<b) (hne : b≠3*t) :
    HasHole (4*b+t) (2*b+1) := by
  obtain ⟨xs,ho⟩ := hasOdd (b+t) (2*t) (by omega) (by omega) (by omega)
  have hc := odd_cracked ht ho
  have hp := crackedToHole_correct (by omega : 1≤b) (by decide : 0≤1) (by omega) hc
  have hm : (3*b+t+1)+b-1=4*b+t := by omega
  simpa only [hm,Nat.sub_zero] using Exists.intro _ hp

end Spider.Paths.HoleRight
