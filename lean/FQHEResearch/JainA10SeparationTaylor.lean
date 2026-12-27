import FQHEResearch.JainA10SeparationJets
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Taylor coordinates for the quotient in (A.11). -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {ι : Type*} [Fintype ι] {r d : ℕ} {z : ι → ℂ}

def jet (x : ℂ) (j : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  (lcoeff ℂ j).comp (aeval (X+C x)).toLinearMap

theorem jet_apply (x : ℂ) (j : ℕ) (g : ℂ[X]) :
    jet x j g = (g.comp (X+C x)).coeff j := rfl

theorem jet_power (x : ℂ) (n j : ℕ) :
    jet x j (X^n) = x^(n-j) * (n.choose j : ℂ) := by
  rw [jet_apply, pow_comp, X_comp, coeff_X_add_C_pow]

theorem dvd_of_jets {g : ℂ[X]} (hz : Function.Injective z)
    (hg : ∀ i, ∀ j : Fin r, jet (z i) j.val g = 0) :
    (∏ i, (X-C (z i))^r) ∣ g := by
  apply Fintype.prod_dvd_of_coprime
  · intro i k hik
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hik)).isUnit).pow
  intro i
  have hd : X^r ∣ g.comp (X+C (z i)) :=
    X_pow_dvd_iff.mpr (fun j hj => hg i ⟨j,hj⟩)
  obtain ⟨p,hp⟩ := hd
  have h := congrArg (fun f : ℂ[X] => f.comp (X-C (z i))) hp
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp, pow_comp] at h
  exact ⟨_,h⟩

theorem degree_node_product (z : ι → ℂ) (r : ℕ) :
    (∏ i, (X-C (z i))^r).natDegree = Fintype.card ι * r := by
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow,natDegree_X_sub_C]

theorem zero_of_jets {g : ℂ[X]} (hz : Function.Injective z)
    (hg : ∀ i, ∀ j : Fin r, jet (z i) j.val g = 0)
    (hd : g.natDegree < Fintype.card ι * r) : g = 0 := by
  by_contra hn
  have h := natDegree_le_of_dvd (dvd_of_jets hz hg) hn
  rw [degree_node_product] at h
  exact not_lt.mpr h hd

/-- Every functional on the bounded degree space killing all multiples
of the node product is a linear combination of the indicated jets. -/
theorem jet_expansion {q : ℕ} {w : Fin (q+1) → ℂ} {L : ℂ[X] →ₗ[ℂ] ℂ}
    (hw : Function.Injective w)
    (hL : ∀ p : ℂ[X], p.natDegree ≤ d-(q+1)*r → L (nodes w r * p) = 0) :
    ∃ c : Fin (q+1) × Fin r → ℂ, ∀ g : ℂ[X], g.natDegree ≤ d →
      L g = ∑ i, ∑ j : Fin r, c (i,j) * jet (w i) j.val g := by
  let V := degreeLE ℂ d
  let J := fun a : Fin (q+1) × Fin r => (jet (w a.1) a.2.val).comp V.subtype
  have hk : ⨅ a, LinearMap.ker (J a) ≤ LinearMap.ker (L.comp V.subtype) := by
    intro g hg
    rw [Submodule.mem_iInf] at hg
    have hz : ∀ i, ∀ j : Fin r, jet (w i) j.val g.val = 0 :=
      fun i j => LinearMap.mem_ker.mp (hg (i,j))
    obtain ⟨p,hp⟩ : nodes w r ∣ g.val := dvd_of_jets hw hz
    have hd : g.val.natDegree ≤ d := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp g.prop)
    change L g.val = 0
    rw [hp] at hd ⊢
    apply hL
    by_cases h : p = 0
    · simp [h]
    have hn : nodes w r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))
    rw [natDegree_mul hn h, nodes, degree_node_product, Fintype.card_fin] at hd
    omega
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (mem_span_of_iInf_ker_le_ker hk)
  refine ⟨c,fun g hg => ?_⟩
  have h := LinearMap.congr_fun hc (⟨g,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hg)⟩ : V)
  rw [LinearMap.sum_apply, Fintype.sum_prod_type] at h
  exact h.symm

end
end FQHEResearch.JainA10Separation
