import Spider.HoleExtension
import Spider.HoleNearOdd
import Spider.HoleNearEven
import Spider.HoleLeftOdd
import Spider.HoleLeftEven
import Spider.HoleCollisionLeft
import Spider.HoleRight
import Spider.HoleRightEven
import Spider.HoleCollisionRight

namespace Spider.Paths

/-- The complete admissible domain of the missing-label path construction.
Every branch below calls a proved construction of an actual finite path. -/
theorem hasHole_complete (m h : Nat) (hh : 3≤h) (hm : 3*h/2-2≤m)
    (hne : m≠2*h-3) : HasHole m h := by
  let b := h/2
  have hbdef : b=h/2 := rfl
  by_cases hodd : h%2=1
  · have hhform : h=2*b+1 := by omega
    have hb : 1≤b := by omega
    rw [hhform] at *
    by_cases hupper : 5*b≤m
    · exact hasHole_upper m (2*b+1) (by omega) (by omega)
    by_cases hright : 4*b≤m
    · let t := m-4*b
      have htdef : t=m-4*b := rfl
      have ht : t<b := by omega
      by_cases hcollision : b=3*t
      · have htpos : 1≤t := by omega
        have hp := HoleCollisionRight.hasHole t htpos
        have hmform : m=13*t := by omega
        have hhform' : 2*b+1=6*t+1 := by omega
        simpa only [←hmform,←hhform'] using hp
      · have hp := HoleRight.hasHole_right_odd_regular b t ht hcollision
        have hmform : 4*b+t=m := by omega
        simpa only [hmform] using hp
    by_cases hcritical : m=3*b-1
    · have hp := hasHole_critical (2*b+1) (by omega)
      have hmform : 3*(2*b+1)/2-2=m := by omega
      simpa only [hmform] using hp
    by_cases hnear : 2*m≤7*b-4
    · let x := m-(3*b-1)
      have hxdef : x=m-(3*b-1) := rfl
      have hx : 2*x+2≤b := by omega
      have hp := hasHole_near_odd b x hx
      have hmform : 3*b+x-1=m := by omega
      simpa only [hmform] using hp
    · let c := 4*b+2-m
      have hcdef : c=4*b+2-m := rfl
      have hc : 4≤c := by omega
      have hb₁ : 2*c-7≤b := by omega
      have hb₂ : c-2≤b := by omega
      by_cases hcollision : b=3*c-12
      · let t := c-4
        have htdef : t=c-4 := rfl
        have ht : 1≤t := by omega
        have hp := HoleCollisionLeft.hasHole t ht
        have hmform : 11*t-2=m := by omega
        have hhform' : 6*t+1=2*b+1 := by omega
        simpa only [hmform,hhform'] using hp
      · have hp := hasHole_left_odd_regular b c hc hb₁ hb₂ hcollision
        have hmform : 4*b+2-c=m := by omega
        simpa only [hmform] using hp
  · have hhform : h=2*b := by omega
    have hb : 2≤b := by omega
    rw [hhform] at *
    by_cases hupper : 5*b-2≤m
    · exact hasHole_upper m (2*b) (by omega) (by omega)
    by_cases hright : 4*b-2≤m
    · let t := m-(4*b-2)
      have htdef : t=m-(4*b-2) := rfl
      have ht : t<b := by omega
      have hp := RightEven.hasHole_right_even b t hb ht
      have hmform : 4*b-2+t=m := by omega
      simpa only [hmform] using hp
    by_cases hnear : 2*m≤7*b-6
    · let x := m-(3*b-2)
      have hxdef : x=m-(3*b-2) := rfl
      have hx : 2*x+2≤b := by omega
      have hp := EvenNear.hasHole_near_even b x hx
      have hmform : 3*b-2+x=m := by omega
      simpa only [hmform] using hp
    · let c := 4*b-m
      have hcdef : c=4*b-m := rfl
      have hc : 4≤c := by omega
      have hb' : 2*c-5≤b := by omega
      have hp := hasHole_left_even b c hc hb'
      have hmform : 4*b-c=m := by omega
      simpa only [hmform] using hp

end Spider.Paths
