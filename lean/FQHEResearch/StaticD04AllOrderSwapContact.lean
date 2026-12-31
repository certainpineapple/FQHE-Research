import FQHEResearch.StaticD04AllOrderRelabelContact
import FQHEResearch.StaticD05PairOrientationCovariance

/-! Exact unordered orientation covariance of every original contact
jet. Changing the relative variable multiplies grade a by (-1)^a,
and the odd anti row has one additional minus sign. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem swap_hasse {i j : Fin s} (hne : i≠j) (a : ℕ) (f : P s) :
    pairHasseJet j i a f=(-1:ℂ)^a • pairHasseJet i j a f := by
  induction a generalizing f with
  | zero => simp [pairHasseJet_zero]
  | succ a ih =>
    have hc : (a.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    apply smul_right_injective _ hc
    change (a.succ:ℂ) • pairHasseJet j i a.succ f =
      (a.succ:ℂ) • ((-1:ℂ)^a.succ • pairHasseJet i j a.succ f)
    rw [pairHasseJet_succ_smul hne.symm,swap_pair_diff,ih]
    have hneg : pairHasseJet i j a (-pairDiff i j f) =
        -pairHasseJet i j a (pairDiff i j f) := by
      rw [show -pairDiff i j f=(-1:ℂ) • pairDiff i j f by simp,
        ← C_mul',pairHasseJet_scale,C_mul']
      simp
    rw [hneg,← pairHasseJet_succ_smul hne,show ∀ g : P s,-g=(-1:ℂ) • g from fun g=>by simp]
    simp only [smul_smul,pow_succ]
    congr 1
    ring

theorem swap_all_jet_row_norm {i j : Fin s} (hne : i≠j) (a c : ℕ)
    (F : Wave s) (b : Pattern s) (k : Fin 3) :
    ‖allJetRow j i a c b k F‖=‖allJetRow i j a c b k F‖ := by
  have hm : pairMix j i F b= -pairMix i j F b := by
    simp only [pairMix,swap_setPair hne,neg_sub]
  have hs : pairPlus j i F b=pairPlus i j F b := by
    simp only [pairPlus,swap_setPair hne,add_comm]
  have hd : pairDouble j i F b=pairDouble i j F b := by
    simp only [pairDouble,swap_setPair hne]
  have ha : pairAnti j i F b= -pairAnti i j F b := by
    simp only [pairAnti,hm,hd,swap_pair_diff i j,neg_add_rev] <;> ring
  have hg : pairGround j i F b=pairGround i j F b := by
    simp only [pairGround,swap_setPair hne,hm,hd,swap_pair_diff i j,map_neg,neg_neg]
  have hD (i j : Fin s) :
      allCenterDouble i j a F b = pairHasseJet i j a (pairDouble i j F b) := rfl
  have hread (f : P s) (z : ℂ) : pairCenterRead i j (z • f)=z • pairCenterRead i j f := by
    rw [← C_mul',← C_mul']
    simp [pairCenterRead,map_mul,zero_slot_C,pairChart]
  have hneg (f : P s) : pairHasseJet i j a (-f)= -pairHasseJet i j a f := by
    rw [show -f=(-1:ℂ) • f by simp,← C_mul',pairHasseJet_scale,C_mul']
    simp
  have hreadneg (f : P s) : pairCenterRead i j (-f)= -pairCenterRead i j f := by
    rw [show -f=(-1:ℂ) • f by simp,hread]
    simp
  rw [all_jet_row_apply,all_jet_row_apply]
  fin_cases k <;> by_cases h0 : c=0 <;> by_cases h1 : c=1 <;> by_cases h2 : c=2 <;>
    simp [h0,h1,h2,allCenterGround_relative hne.symm,allCenterGround_relative hne,
      allCenterPlus_relative hne.symm,allCenterPlus_relative hne,allCenterAnti_relative,hD,
      hm,hs,hd,ha,hg,swap_hasse hne,hneg,swap_center_read hne,hread,hreadneg,C_mul',
      relabel_fischer_norm,map_smul,norm_smul]

theorem swap_all_weighted_row_norm {i j : Fin s} (hne : i≠j) (p : ℕ)
    (F : Wave s) (z : Pattern s × (StaticD01.Order p × Fin 3)) :
    ‖allWeightedRow p j i z F‖=‖allWeightedRow p i j z F‖ := by
  unfold allWeightedRow
  by_cases h : z.1 i=false ∧ z.1 j=false ∧
      (z.2.1.val.1.val+z.2.1.val.2.val+1)%2=p%2
  · have hr : z.1 j=false ∧ z.1 i=false ∧
        (z.2.1.val.1.val+z.2.1.val.2.val+1)%2=p%2 := ⟨h.2.1,h.1,h.2.2⟩
    simp only [if_pos h,if_pos hr,LinearMap.smul_apply,norm_smul,swap_all_jet_row_norm hne]
  · have hr : ¬(z.1 j=false ∧ z.1 i=false ∧
        (z.2.1.val.1.val+z.2.1.val.2.val+1)%2=p%2) :=
      fun he=>h ⟨he.2.1,he.1,he.2.2⟩
    simp only [if_neg h,if_neg hr]

theorem swap_all_contact {i j : Fin s} (hne : i≠j) (p : ℕ) (F : Wave s) :
    contact j i p F=contact i j p F := by
  rw [all_contact_mass hne.symm,all_contact_mass hne]
  simp only [Four.mass,swap_all_weighted_row_norm hne]

end
end FQHEResearch.StaticD05
