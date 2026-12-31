import FQHEResearch.StaticD04AllOrderHasse
import FQHEResearch.StaticD05ActualContactRows

/-! Exact arbitrary outer-degree D.2 Gaussian jet energies.
The holomorphic coefficient is re-expanded in the already verified
orthogonal zero/one/two center-cyclotron packets. This construction
avoids commuting Hasse derivatives with center derivatives. -/
namespace FQHEResearch.StaticD05
open MeasureTheory StaticD03.Plane StaticD04 StaticD01 MvPolynomial Sector
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def allCenterDouble (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) : P s :=
  pairHasseJet i j a (F (setPair i j b true true))

def allCenterPlus (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) : P s :=
  pairHasseJet i j a (leftBar i j F b)+pairHasseJet i j a (rightBar i j F b)+
    pairCommon i j (allCenterDouble i j a F b)

def allCenterGround (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) : P s :=
  pairHasseJet i j a (regular i j F b)+ C (1/2:ℂ)*pairCommon i j (allCenterPlus i j a F b)-
    C (1/4:ℂ)*pairCommon i j (pairCommon i j (allCenterDouble i j a F b))

def allCenterAnti (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) : P s :=
  pairHasseJet i j a (rightBar i j F b)-pairHasseJet i j a (leftBar i j F b)

theorem all_pair_hol_packet {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) (u : Sample s) :
    ((series i j F b (gaussian i u)).coeff a).coeff 0 =
      guidingCenterPacket i
        (pairCenterRead i j (allCenterGround i j a F b))
        (pairCenterRead i j (allCenterPlus i j a F b))
        (pairCenterRead i j (allCenterDouble i j a F b)) u := by
  rw [pair_series_all_coeff,if_pos rfl,actual_center_packet_apply hne]
  simp only [pairOrdJet_hasse,allCenterGround,allCenterPlus,allCenterDouble,
    map_sub,map_add,map_mul,pairCenterEval,eval_C]
  ring

theorem all_pair_anti_value {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) (u : Sample s) :
    ((series i j F b (gaussian i u)).coeff a).coeff 1 =
      guidingValue (pairCenterRead i j (allCenterAnti i j a F b)) u := by
  rw [pair_series_all_coeff]
  simp only [Nat.one_ne_zero,if_false,if_true,pairOrdJet_hasse]
  change _ = Sector.evaluate u (pairCenterRead i j (allCenterAnti i j a F b))
  simp only [pairCenterRead,← pair_center_chart_eval hne u,allCenterAnti,map_sub]

theorem all_pair_double_anti_value {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) (u : Sample s) :
    ((series i j F b (gaussian i u)).coeff a).coeff 2 =
      -guidingValue (pairCenterRead i j (allCenterDouble i j a F b)) u := by
  rw [pair_series_all_coeff]
  norm_num
  rw [pairOrdJet_hasse]
  change pairCenterEval i j (gaussian i u) _ =
    Sector.evaluate u (pairCenterRead i j (allCenterDouble i j a F b))
  simp only [pairCenterRead,← pair_center_chart_eval hne u,allCenterDouble]

theorem all_pair_hol_energy {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b a 0 =
      ‖pairCenterRead i j (allCenterGround i j a F b)‖^2+
      (1/2:ℝ)*‖pairCenterRead i j (allCenterPlus i j a F b)‖^2+
      (1/2:ℝ)*‖pairCenterRead i j (allCenterDouble i j a F b)‖^2 := by
  unfold actualJetEnergy
  simp_rw [all_pair_hol_packet hne]
  exact guiding_center_packet_norm _ _ _ _

theorem all_pair_anti_energy {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b a 1 = ‖pairCenterRead i j (allCenterAnti i j a F b)‖^2 := by
  unfold actualJetEnergy
  simp_rw [all_pair_anti_value hne]
  exact gaussian_norm _

theorem all_pair_double_anti_energy {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b a 2 = ‖pairCenterRead i j (allCenterDouble i j a F b)‖^2 := by
  unfold actualJetEnergy
  simp_rw [all_pair_double_anti_value hne,norm_neg]
  exact gaussian_norm _

theorem all_pair_high_anti_energy (i j : Fin s)
    (a c : ℕ) (hc : 2<c) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b a c = 0 := by
  unfold actualJetEnergy
  have h0 : c≠0 := by omega
  have h1 : c≠1 := by omega
  have h2 : c≠2 := by omega
  simp_rw [pair_series_all_coeff,if_neg h0,if_neg h1,if_neg h2,norm_zero,zero_pow (by decide : 2≠0)]
  simp

end
end FQHEResearch.StaticD05
