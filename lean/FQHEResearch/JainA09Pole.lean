import FQHEResearch.JainA09Invariant
import FQHEResearch.JainA09Cap
import FQHEResearch.JainA09Slice

/-! Paper I, §26. Retain every labelled coefficient at t, with
its spectator monomial intact. No choice of multiplicity basis. -/

open MvPolynomial
namespace FQHEResearch.JainA09Pole
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA09Cap
open FQHEResearch.JainA09Slice
open FQHEResearch.JainA09Invariant

variable {N M t m : ℕ} {S : Finset (Fin (N+1))} {U V : Submodule ℂ (H N M)}

noncomputable def poleFlux (S : Finset (Fin (N+1))) (t : ℕ) : FluxSpace N M →ₗ[ℂ] FluxSpace N M :=
  ((slice S t).comp (FluxSpace N M).subtype).codRestrict (FluxSpace N M) (by
    intro f i
    apply degreeOf_le_iff.mpr
    intro d hd
    have h := (slice_support (S:=S) (t:=t) (f:=f.val) (d:=d) (mem_support_iff.mp hd)).2
    exact (monomial_le_degreeOf i (mem_support_iff.mpr h)).trans (f.prop i))

noncomputable def pole (S : Finset (Fin (N+1))) (t : ℕ) : H N M →ₗ[ℂ] H N M :=
  transport (poleFlux S t)

theorem pole_weight (f : FluxSpace N M) (hZ : zFlux S f = weightAt M S m • f) (t : ℕ) :
    pole S t (physicalEquiv _ _ f) = if m = t then physicalEquiv _ _ f else 0 := by
  rw [pole,transport_apply]
  have hh : poleFlux S t f = if m = t then f else 0 := by
    apply Subtype.ext
    ext d
    change coeff d (slice S t f.val) = _
    rw [coeff_slice]
    by_cases hd : coeff d f.val = 0
    · split_ifs <;> simp [hd]
    · rw [euler_eigen_degree S m _ (weight_euler hZ) d hd]
      split <;> simp
  rw [hh]
  split <;> simp

theorem invariant_induction (hU : Invariant S U)
    (h : ∀ (f : FluxSpace N M) (m : ℕ), f ≠ 0 → physicalEquiv _ _ f ∈ U →
      raiseFlux S f = 0 → zFlux S f = weightAt M S m • f →
      ∀ r, physicalEquiv _ _ (descent (lowerFlux S) r f) ∈ V) : U ≤ V := by
  rw [← actual_physical_highest_span S U hU.raise hU.lower hU.height]
  apply Submodule.span_le.mpr
  intro w hw
  obtain ⟨x,hx,ell,r,⟨hr,hz⟩,rfl⟩ := hw
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [transported_descent]
  by_cases hn : f = 0
  · have he (j : ℕ) : descent (lowerFlux (M:=M) S) j 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [descent,ih,map_zero]
    rw [hn,he,map_zero]
    exact V.zero_mem
  rw [transport_apply,← map_zero (physicalEquiv N M)] at hr
  rw [transport_apply,← map_smul] at hz
  have hZ := (physicalEquiv N M).injective hz
  obtain ⟨m,_,he⟩ := highest_actual_weight S f ell hn hZ
  rw [he] at hZ
  exact h f m hn hx ((physicalEquiv N M).injective hr) hZ r

theorem stable_pole (hU : Invariant S U) (t : ℕ) : Stable (pole S t) U := by
  suffices U ≤ U.comap (pole S t) from fun _ hx => this hx
  apply invariant_induction hU
  intro f m _ hf _ hZ r
  rw [Submodule.mem_comap,pole_weight _ (descendant_flux_weight S f m r hZ)]
  split
  · rw [← transported_descent]
    exact descent_mem _ _ hU.lower _ hf r
  · exact U.zero_mem

end FQHEResearch.JainA09Pole
