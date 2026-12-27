import FQHEResearch.JainA05RankStabilityGrade
import FQHEResearch.JainA05Alternant
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Paper I, §11. The unrestricted local row space is generated
by the two ordinary monomial families. No degree cutoff on A or
B is needed to pass to the homogeneous component. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05Alternant JainA05RowSweep JainA02RelativeIdeal
open MvPolynomial (homogeneousComponent homogeneousComponent_of_mem)

variable {p q : ℕ}

noncomputable def ordinary (b : Bool × ℕ) : Row :=
  if b.1 then (derivative (X^b.2), X^b.2) else (X^b.2,0)

def ordinaryWeight (b : Bool × ℕ) : ℕ := if b.1 then b.2 else b.2+1

theorem ordinary_grade (b : Bool × ℕ) : RowGrade (ordinary b) (ordinaryWeight b) := by
  obtain ⟨b,j⟩ := b
  cases b <;> cases j <;>
    simp [ordinary, ordinaryWeight, RowGrade, derivative_X_pow, coeff_X_pow, coeff_C_mul,
      coeff_natCast_mul, coeff_one, add_mul]
  intro k hk
  by_contra h
  simp [h] at hk

private theorem ordinary_mem (b : Bool) (F : ℂ[X]) :
    (if b then (derivative F,F) else (F,0)) ∈ Submodule.span ℂ (Set.range ordinary) := by
  let U := Submodule.span ℂ (Set.range ordinary)
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    cases b <;> simpa [Prod.mk_add_mk] using U.add_mem hF hG
  | monomial j c =>
    have h := U.smul_mem c (show ordinary (b,j) ∈ U from Submodule.subset_span ⟨(b,j),rfl⟩)
    cases b <;> simpa [ordinary, Prod.smul_mk, smul_eq_C_mul, C_mul_X_pow_eq_monomial,
      ← derivative_C_mul] using h

theorem ordinary_span (R : Row) : R ∈ Submodule.span ℂ (Set.range ordinary) := by
  have h := (Submodule.span ℂ (Set.range ordinary)).add_mem
    (ordinary_mem false (R.1-derivative R.2)) (ordinary_mem true R.2)
  simpa [Prod.mk_add_mk] using h

theorem localDet_ordinary_span (hp : 1 ≤ p) (r : Fin (q+1) → Row)
    (V : Submodule ℂ (P q))
    (h : ∀ b : Fin (q+1) → Bool × ℕ, localDet p (ordinary ∘ b) ∈ V) :
    localDet p r ∈ V := by
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (ordinary_span (r i))
  let F := (exchange q p).compMultilinearMap
    (sweepRows ((chargedVandermonde : P q)^p))
  have he : (fun i => ∑ b ∈ (c i).support, c i b • ordinary b) = r := funext hc
  rw [localDet_exchange hp]
  change F r ∈ V
  rw [← he, F.map_sum_finset (α := fun _ => Bool × ℕ)
    (fun i b => c i b • ordinary b) (fun i => (c i).support)]
  refine V.sum_mem fun b _ => ?_
  rw [F.map_smul_univ (fun i => c i (b i)) (fun i => ordinary (b i))]
  apply V.smul_mem
  have hb := h b
  rw [localDet_exchange hp] at hb
  exact hb

theorem Ugrade_ordinary (hp : 1 ≤ p) (t : ℕ) :
    Ugrade q p t = Submodule.span ℂ (Set.range (fun b : Fin (q+1) → Bool × ℕ =>
      homogeneousComponent t (localDet p (ordinary ∘ b)))) := by
  apply le_antisymm
  · let V := Submodule.span ℂ (Set.range (fun b : Fin (q+1) → Bool × ℕ =>
      homogeneousComponent t (localDet p (ordinary ∘ b))))
    have h : U q p ≤ V.comap (homogeneousComponent t) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r,rfl⟩
      exact localDet_ordinary_span hp r _ (fun b => Submodule.subset_span ⟨b,rfl⟩)
    intro f hf
    have hm : homogeneousComponent t f ∈ V := h hf.1
    rw [homogeneousComponent_of_mem hf.2, if_pos rfl] at hm
    exact hm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,rfl⟩
    exact localDet_component_mem p t _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i))

end FQHEResearch.JainA05RankStability.Exterior
