import FQHEResearch.StaticD05ActualPairRowBinding
import FQHEResearch.StaticD05ContactIdentity

/-! Exact finite-row oscillator expression for the ORIGINAL D.2
contact at arbitrary labelled particle number for p=1,2. -/
namespace FQHEResearch.StaticD05
open MeasureTheory StaticD03.Plane StaticD04 StaticD01 Sector
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def actualJetEnergy (i j : Fin s) (F : Wave s) (b : Pattern s) (a c : ℕ) : ℝ :=
  ∫ u, ‖((series i j F b (gaussian i u)).coeff a).coeff c‖^2 ∂sphere s

def actualRowEnergy (p : ℕ) (i j : Fin s) (F : Wave s) (b : Pattern s) : ℝ :=
  ‖actualPairRow p i j F b 0‖^2 +
    (1/2:ℝ)*‖actualPairRow p i j F b 1‖^2 +
    (1/2:ℝ)*‖actualPairRow p i j F b 2‖^2 +
    if p=1 then 0 else ‖actualPairRow p i j F b 3‖^2

theorem actual_pair_hol_energy {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b (p-1) 0 =
      ‖actualPairRow p i j F b 0‖^2 +
      (1/2:ℝ)*‖actualPairRow p i j F b 1‖^2 +
      (1/2:ℝ)*‖actualPairRow p i j F b 2‖^2 := by
  unfold actualJetEnergy
  simp_rw [actual_pair_hol_packet hp hne]
  exact guiding_center_packet_norm _ _ _ _

theorem actual_pair_anti_energy {i j : Fin s} (hne : i ≠ j) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b 0 1 = ‖actualPairRow 2 i j F b 3‖^2 := by
  unfold actualJetEnergy
  simp_rw [actual_pair_anti_value hne]
  exact gaussian_norm _

theorem actual_contact_rows {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) :
    contact i j p F = (planeWeight p/2) *
      ∑ b : Pattern s, if b i=false ∧ b j=false then actualRowEnergy p i j F b else 0 := by
  unfold contact
  apply congrArg ((planeWeight p / 2) * ·)
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hs : b i=false ∧ b j=false
  · rw [if_pos hs]
    change (∑ o : Order p, if b i=false ∧ b j=false ∧
      (o.val.1.val+o.val.2.val+1)%2=p%2 then actualJetEnergy i j F b o.val.1.val o.val.2.val else 0) = _
    simp only [hs.1,hs.2,true_and]
    rcases hp with rfl | rfl
    · rw [Four.order_one]
      change actualJetEnergy i j F b (1-1) 0 = _
      rw [actual_pair_hol_energy (Or.inl rfl) hne]
      simp [actualRowEnergy]
    · rw [Four.order_two]
      change actualJetEnergy i j F b (2-1) 0+actualJetEnergy i j F b 0 1 = _
      rw [actual_pair_hol_energy (Or.inr rfl) hne,actual_pair_anti_energy hne]
      simp [actualRowEnergy]
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun o _ => if_neg ?_
    intro h
    exact hs ⟨h.1,h.2.1⟩

end
end FQHEResearch.StaticD05
