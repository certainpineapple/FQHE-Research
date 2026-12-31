import FQHEResearch.StaticD05PacketJet

/-! Exact integrated jet energies at fixed spectator pattern.
All four masses use the outgoing total guiding degree. -/

namespace FQHEResearch.StaticD05.Four
open MeasureTheory StaticD03.Plane StaticD01
noncomputable section

def rowMass (p M : ℕ) (e : Fin 6) (s : Pattern 4) (F : Wave 4) (a : Fin 4) :=
  ‖output p M e (s,a) F‖^2 / ((M + index p e s a).factorial : ℝ)

def jetEnergy (e : Fin 6) (s : Pattern 4) (F : Wave 4) (a b : ℕ) :=
  ∫ u, ‖((displaced e s F u).coeff a).coeff b‖^2 ∂sphere 4

variable (p : ℕ) {M : ℕ} (e : Fin 6) (s : Pattern 4) {F : Wave 4} {x : P 4}

theorem rowMass_eq (hF : F ∈ Lifts (M+1) x) (a : Fin 4) :
    let f := chart e (source p e s F a)
    scalar f f = (rowMass p M e s F a : ℂ) := by
  have hr : Relative 4 (M+index p e s a) (center e (source p e s F a)) := by
    rw [center_source]; exact (grade_row p e s a hF).1
  dsimp only
  rw [chart_norm hr,center_source]
  rfl

theorem bar_energy (hF : F ∈ Lifts (M+1) x) :
    jetEnergy e s F 0 1 = rowMass p M e s F 3 := by
  have he : jetEnergy e s F 0 1 =
      ∫ u, ‖value (chart e (anti e s F)) u‖^2 ∂sphere 4 := by
    unfold jetEnergy
    simp_rw [displaced_bar]
    rfl
  rw [he]
  apply Complex.ofReal_injective
  rw [bracket_sq]
  exact rowMass_eq p e s hF 3

theorem hol_energy (hp : p = 1 ∨ p = 2) (hF : F ∈ Lifts (M+1) x) :
    jetEnergy e s F (p-1) 0 =
      rowMass p M e s F 0 + 1/2 * rowMass p M e s F 1 + 1/2 * rowMass p M e s F 2 := by
  unfold jetEnergy
  simp_rw [hol_packet e s F _ hp]
  apply Complex.ofReal_injective
  rw [bracket_sq,centerPacket_inner,rowMass_eq p e s hF,rowMass_eq p e s hF,rowMass_eq p e s hF]
  push_cast
  rfl

def sumRows (p M : ℕ) (e : Fin 6) (s : Pattern 4) (F : Wave 4) :=
  ∑ a, rowWeight p a * rowMass p M e s F a

theorem cost_sum :
    cost p M e F = planeWeight p / 8 * ∑ s, sumRows p M e s F := by
  unfold cost sumRows
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [weight,rowMass]
  ring

end
end FQHEResearch.StaticD05.Four
