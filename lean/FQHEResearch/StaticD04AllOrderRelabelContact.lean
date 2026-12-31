import FQHEResearch.StaticD04AllOrderOccupied
import FQHEResearch.StaticD05RelabelContactCovariance

/-! All relative Hasse jets and weighted physical rows are exactly
covariant under particle relabeling. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem relabel_hasse {i j : Fin s} (hne : i≠j) (σ : Equiv.Perm (Fin s)) (a : ℕ) (f : P s) :
    pairHasseJet (σ i) (σ j) a (rename σ f)=rename σ (pairHasseJet i j a f) := by
  induction a generalizing f with
  | zero => simp [pairHasseJet_zero]
  | succ a ih =>
    have hc : (a.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    apply smul_right_injective _ hc
    change (a.succ:ℂ) • pairHasseJet (σ i) (σ j) a.succ (rename σ f) =
      (a.succ:ℂ) • rename σ (pairHasseJet i j a.succ f)
    rw [pairHasseJet_succ_smul (fun h=>hne (σ.injective h)),← map_smul,
      pairHasseJet_succ_smul hne,relabel_pair_diff,ih]

theorem relabel_all_jet_row (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) (a c : ℕ) (F : Wave s) (b : Pattern s) (k : Fin 3) :
    allJetRow (σ i) (σ j) a c b k (relabelWave σ F)=
      rename σ (allJetRow i j a c (b∘σ) k F) := by
  have hm : pairMix (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairMix i j F (b∘σ)) := by
    simp only [pairMix,relabelWave,relabel_setPair,map_sub]
  have hp : pairPlus (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairPlus i j F (b∘σ)) := by
    simp only [pairPlus,relabelWave,relabel_setPair,map_add]
  have hd : pairDouble (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairDouble i j F (b∘σ)) := by
    simp only [pairDouble,relabelWave,relabel_setPair]
  have ha : pairAnti (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairAnti i j F (b∘σ)) := by
    simp only [pairAnti,hm,hd,relabel_pair_diff,map_add]
  have hg : pairGround (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairGround i j F (b∘σ)) := by
    simp only [pairGround,hm,hd,relabelWave,relabel_setPair,relabel_pair_diff,
      map_sub,map_mul,rename_C]
  have hn : σ i≠σ j := fun h=>hne (σ.injective h)
  have hD (i j : Fin s) (G : Wave s) (b : Pattern s) :
      allCenterDouble i j a G b=pairHasseJet i j a (pairDouble i j G b) := rfl
  have hs (f : P s) : rename σ (pairRoot • f)=pairRoot • rename σ f := by
    rw [← IsScalarTower.algebraMap_smul ℂ pairRoot f,
      ← IsScalarTower.algebraMap_smul ℂ pairRoot (rename σ f),← C_mul',← C_mul',map_mul,rename_C]
  rw [all_jet_row_apply,all_jet_row_apply]
  fin_cases k <;> by_cases h0 : c=0 <;> by_cases h1 : c=1 <;> by_cases h2 : c=2 <;>
    simp [h0,h1,h2,allCenterGround_relative hn,allCenterGround_relative hne,
      allCenterPlus_relative hn,allCenterPlus_relative hne,allCenterAnti_relative,
      hD,relabel_hasse hne,relabel_center_read σ hne,hg,hp,hd,ha,C_mul'] <;> exact (hs _).symm

theorem relabel_all_weighted_row (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) (p : ℕ) (F : Wave s) (b : Pattern s) (k : StaticD01.Order p × Fin 3) :
    allWeightedRow p (σ i) (σ j) (b,k) (relabelWave σ F)=
      rename σ (allWeightedRow p i j (b∘σ,k) F) := by
  simp only [allWeightedRow,Prod.fst,Prod.snd,Function.comp_apply]
  split_ifs
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,relabel_all_jet_row σ hne]
    simp [C_mul']
  · simp

theorem relabel_all_contact (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) (p : ℕ) (F : Wave s) :
    contact (σ i) (σ j) p (relabelWave σ F)=contact i j p F := by
  rw [all_contact_mass (fun h=>hne (σ.injective h)),all_contact_mass hne]
  unfold Four.mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [relabel_all_weighted_row σ hne,relabel_fischer_norm]
  let e : Pattern s ≃ Pattern s :=
    {toFun:=fun b=>b∘σ,invFun:=fun b=>b∘σ.symm,
      left_inv:=by intro b; funext i; simp,
      right_inv:=by intro b; funext i; simp}
  exact Equiv.sum_comp e (fun b=>∑ k : StaticD01.Order p × Fin 3,
    ‖allWeightedRow p i j (b,k) F‖^2)

end
end FQHEResearch.StaticD05
