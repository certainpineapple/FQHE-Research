import FQHEResearch.StaticD06JetIndex

/-! Contact weights from the dilation, the radial Jacobian and the
center cyclotron moments, including the bottom two values of q. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

theorem radial_scale (p : ℕ) : StaticD01.planeWeight p / 2 = scale p := by
  rw [StaticD01.planeWeight,scale]
  ring

variable (p M : ℕ) (e : Edge) (c : Spin) (F : Wave 4) (q : ℕ)

def channelMass (M : ℕ) (e : Edge) (c : Spin) (F : Wave 4) (q : ℕ) (i : Channel) :=
  fockMass (outgoing M q c) (outputRow e q c i F)

theorem channel_00 :
    shiftedTerm p M e c F 0 0 q = scale p * jetFactor p q 0 * channelMass M e c F q 0 := by
  by_cases h : 2 ≤ q
  · obtain ⟨a,rfl⟩ : ∃ a, q = a+2 := ⟨q-2,by omega⟩
    simp [shiftedTerm,jetTerm,radial_scale,row_00,channelMass,jetFactor,
      show (a+2)%2 = a%2 by omega]
  · simp [shiftedTerm,jetFactor,h]

theorem channel_10 :
    shiftedTerm p M e c F 1 0 q = scale p * jetFactor p q 1 * channelMass M e c F q 1 := by
  cases q with
  | zero => simp [shiftedTerm,jetFactor]
  | succ a =>
    simp [shiftedTerm,jetTerm,radial_scale,row_10,channelMass,jetFactor]

theorem channel_01 :
    shiftedTerm p M e c F 0 1 q = scale p * jetFactor p q 3 * channelMass M e c F q 3 := by
  cases q with
  | zero => simp [shiftedTerm,jetFactor]
  | succ a =>
    simp [shiftedTerm,jetTerm,radial_scale,row_01,channelMass,jetFactor]
    split_ifs <;> first | omega | ring

theorem channel_double :
    shiftedTerm p M e c F 0 2 q + shiftedTerm p M e c F 2 0 q =
      scale p * jetFactor p q 2 * channelMass M e c F q 2 := by
  have hn (d : ℕ) (f : P 4) : fockMass d (-f) = fockMass d f := by simp [fockMass]
  simp [shiftedTerm,jetTerm,radial_scale,row_20,row_02,channelMass,jetFactor,
    Nat.factorial,hn,show (q+2)%2 = q%2 by omega]
  split_ifs <;> first | omega | ring

theorem planar_eq (hp : 3 ≤ p) :
    planarContact p M e F = oscillatorContact p M e F := by
  rw [planarContact,oscillatorContact,Finset.sum_comm (s := Finset.range (p+2))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_five _ _ _ _ _ hp]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [channel_00,channel_10,channel_double,channel_01]
  simp only [channelMass,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

end
end FQHEResearch.StaticD06
