import FQHEResearch.ChargedB02QHProjectionAll
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedB02QHNonemptyLinear (κ : ℂ) (n h : ℕ) :
    (chargedB02HighIndex h (n+h+3)→ℂ)→ₗ[ℂ]MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ where
  toFun:=chargedB02QHProjection_nonempty κ n h
  map_add' f g := by
    classical
    simp only [chargedB02QHProjection_nonempty,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    simp only [chargedB02QHProjection_nonempty,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_assoc]

noncomputable def chargedB02QHAllLinear (κ : ℂ) (h : ℕ) :
    (chargedB02HighIndex h (h+2)→ℂ)→ₗ[ℂ]MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ where
  toFun:=chargedB02QHProjection_all κ h
  map_add' f g := by
    classical
    simp only [chargedB02QHProjection_all,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c f := by
    classical
    simp only [chargedB02QHProjection_all,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      Algebra.smul_def,MvPolynomial.algebraMap_eq,Finset.mul_sum,mul_assoc]

theorem chargedB02HighIndex_card (b c : ℕ) :
    Fintype.card (chargedB02HighIndex b c)=Nat.choose c b := by
  classical
  simp [chargedB02HighIndex,Finset.card_powersetCard]

theorem chargedB02QHNonempty_finrank (κ : ℂ) (hκ : κ≠0) (n h : ℕ) :
    Module.finrank ℂ (LinearMap.range (chargedB02QHNonemptyLinear κ n h))=Nat.choose (n+h+3) h := by
  rw [←(LinearEquiv.ofInjective _ (chargedB02QHProjection_injective_nonempty κ hκ n h)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [chargedB02HighIndex_card]

theorem chargedB02QHAll_finrank (κ : ℂ) (hκ : κ≠0) (h : ℕ) (hh : 0<h) :
    Module.finrank ℂ (LinearMap.range (chargedB02QHAllLinear κ h))=Nat.choose (h+2) h := by
  rw [←(LinearEquiv.ofInjective _ (chargedB02QHProjection_injective_all κ hκ h hh)).finrank_eq,
    Module.finrank_pi_fintype]
  simp [chargedB02HighIndex_card]

noncomputable def chargedB02PhysicalKappa (n d : ℕ) : ℂ :=
    ((2*(2*n-1):ℕ):ℂ)-((n+d:ℕ):ℂ)/2

theorem chargedB02PhysicalKappa_ne_zero (n d : ℕ)
    (hn : 0<n) (hd : 1≤d) (hnd : d≤n+1) : chargedB02PhysicalKappa n d≠0 := by
  intro he
  have hre := congrArg Complex.re he
  have hreal : (0:ℝ)<((2*(2*n-1):ℕ):ℝ)-((n+d:ℕ):ℝ)/2 := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*n)]
    push_cast
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    have h2 : (d:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hnd
    linarith
  have hz : ((2*(2*n-1):ℕ):ℝ)-((n+d:ℕ):ℝ)/2=(0:ℝ) := by
    simpa [chargedB02PhysicalKappa] using hre
  exact hreal.ne' hz

/-- Exact arbitrary +d physical counts and image dimension of original
B02 Eq8. The all-pair (d=1) and nonempty residual (d≥2) branches both
use actual pair extraction, not the full B01 theorem. -/
theorem chargedB02_QH_original_branches (n d : ℕ)
    (hn : 0<n) (hd : 1≤d) (hnd : d≤n+1) :
    let κ := chargedB02PhysicalKappa n d
    (d=1 →
      Function.Injective (chargedB02QHAllLinear κ n) ∧
      Module.finrank ℂ (LinearMap.range (chargedB02QHAllLinear κ n))=Nat.choose (n+d+1) (2*d)) ∧
    (2≤d →
      Function.Injective (chargedB02QHNonemptyLinear κ (2*d-3) (n+1-d)) ∧
      Module.finrank ℂ (LinearMap.range (chargedB02QHNonemptyLinear κ (2*d-3) (n+1-d)))=
        Nat.choose (n+d+1) (2*d)) := by
  dsimp only
  have hκ := chargedB02PhysicalKappa_ne_zero n d hn hd hnd
  constructor
  · intro he
    subst d
    refine ⟨chargedB02QHProjection_injective_all _ hκ n hn,?_⟩
    rw [chargedB02QHAll_finrank _ hκ n hn]
    change Nat.choose (n+2) n=Nat.choose (n+2) 2
    simpa only [show n+2-2=n by omega] using (Nat.choose_symm (by omega : 2≤n+2))
  · intro h2
    refine ⟨chargedB02QHProjection_injective_nonempty _ hκ _ _,?_⟩
    rw [chargedB02QHNonempty_finrank _ hκ]
    have hc : 2*d-3+(n+1-d)+3=n+d+1 := by omega
    rw [hc,show n+1-d=n+d+1-2*d by omega,
      Nat.choose_symm (by omega : 2*d≤n+d+1)]

end FQHEResearch
