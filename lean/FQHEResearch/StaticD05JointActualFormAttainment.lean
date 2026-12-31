import FQHEResearch.StaticD05JointActualStrict
import FQHEResearch.StaticD05ActualContactGram

/-! Genuine finite-dimensional continuous form of all four internal
contacts on the concrete actual joint sector. No abstract coercivity
or attainment certificate is assumed. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def weightedRowLinear (p : ℕ) (i j : Fin s) (z : Pattern s × Fin 4) :
    Wave s→ₗ[ℂ] P s where
  toFun F := weightedPairRow p i j F z
  map_add' F G := by
    by_cases h : z.1 i=false ∧ z.1 j=false
    · simp only [weightedPairRow,if_pos h,actual_pair_row_add,mul_add]
    · simp only [weightedPairRow,if_neg h,zero_add]
  map_smul' c F := by
    exact weighted_pair_row_smul p i j F c z

theorem actual_contact_continuous_of_linear {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E→ₗ[ℂ] Wave s)
    {p : ℕ} (hp : p=1 ∨ p=2) {i j : Fin s} (hne : i≠j) :
    Continuous (fun x:E=>contact i j p (L x)) := by
  simp_rw [contact_weighted_mass hp hne,Four.mass]
  refine continuous_finset_sum _ fun z _=> ?_
  exact (((weightedRowLinear p i j z).comp L).continuous_of_finiteDimensional.norm.pow 2)

def jointForget (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : actualJointSpace p r→ₗ[ℂ] Wave 5 :=
  (actualWaveDegreeSpace 5 (4*(p-1))).subtype.comp (actualJointSpace p r).subtype

private theorem joint_energy_continuous_generic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : E→ₗ[ℂ] Wave 5)
    {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    Continuous (fun F : E => jointNorthEnergy p r (L F)+jointSouthEnergy p r (L F)) := by
  have hL : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have hR : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  unfold jointNorthEnergy jointSouthEnergy
  apply Continuous.add
  · refine continuous_finset_sum _ fun k _=> ?_
    exact actual_contact_continuous_of_linear L hp (fun h=>edge_ne k (hL h))
  · exact actual_contact_continuous_of_linear L hp
      (fun h=> (by decide : (0:Fin 2)≠1) (hR h))

private theorem joint_energy_continuous_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (S : Submodule ℂ E)
    (L : E→ₗ[ℂ] Wave 5) {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    Continuous (fun F : S => jointNorthEnergy p r (L F.val)+jointSouthEnergy p r (L F.val)) :=
  joint_energy_continuous_generic (L.comp S.subtype) hp r

theorem joint_actual_continuous {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : Continuous (jointActualEnergy p r) := by
  exact joint_energy_continuous_submodule (actualJointSpace p r)
    (actualWaveDegreeSpace 5 (4*(p-1))).subtype hp r

theorem joint_actual_form {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) : Form (jointActualEnergy p r) where
  cont := joint_actual_continuous hp r
  scale a F := by
    have he : a • F=(a:ℂ) • F := by
      rw [← IsScalarTower.algebraMap_smul ℂ a F] <;> rfl
    rw [he]
    change jointNorthEnergy p r ((a:ℂ) • F.val.val)+
      jointSouthEnergy p r ((a:ℂ) • F.val.val)=_
    have hL : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
    have hR : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
    have hN (k : Fin 3) := actual_contact_smul hp
      (fun h=>edge_ne k (hL h)) F.val.val (a:ℂ)
    have hS := actual_contact_smul hp
      (fun h=> (by decide : (0:Fin 2)≠1) (hR h)) F.val.val (a:ℂ)
    simp only [jointNorthEnergy,jointSouthEnergy,jointActualEnergy,hN,hS,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,← Finset.mul_sum,mul_add]
  nonneg F := add_nonneg (joint_north_nonneg p r F.val.val) (contact_nonneg _ _ _)

def actualJointFixed (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (x : P 5) :
    Set (actualJointSpace p r) := {F | F.val.val (fun _=>false)=x}

private theorem fixed_submodule_closed_generic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (S : Submodule ℂ E)
    (L : E→ₗ[ℂ] Wave 5) (x : P 5) :
    IsClosed {F : S | (L F.val) (fun _=>false)=x} := by
  let K : S→ₗ[ℂ] P 5 :=
    (LinearMap.proj (fun _ : Fin 5=>false)).comp (L.comp S.subtype)
  exact isClosed_eq K.continuous_of_finiteDimensional continuous_const

theorem actual_joint_fixed_closed (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (x : P 5) :
    IsClosed (actualJointFixed p r x) := by
  exact fixed_submodule_closed_generic (actualJointSpace p r)
    (actualWaveDegreeSpace 5 (4*(p-1))).subtype x

private theorem attained_submodule_generic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (S : Submodule ℂ E)
    (q : S→ℝ) (A : Set S) (hq : Form q)
    (hs : ∀ F : S, F≠0 → 0<q F) (hc : IsClosed A) (hn : A.Nonempty) :
    ∃ F∈A, minimum q A=q F := by
  letI : FiniteDimensional ℝ S := FiniteDimensional.trans ℝ ℂ _
  exact attained hq hs hc hn

theorem actual_joint_attained {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) (x : P 5)
    (hn : (actualJointFixed p r x).Nonempty) :
    ∃ F∈actualJointFixed p r x,
      minimum (jointActualEnergy p r) (actualJointFixed p r x)=jointActualEnergy p r F := by
  exact attained_submodule_generic (actualJointSpace p r) (jointActualEnergy p r)
    (actualJointFixed p r x) (joint_actual_form hp r)
    (fun F hF=>joint_actual_strict hp F hF) (actual_joint_fixed_closed p r x) hn

end
end FQHEResearch.StaticD05
