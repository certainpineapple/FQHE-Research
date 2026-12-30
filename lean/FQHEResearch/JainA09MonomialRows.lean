import FQHEResearch.JainA05RankStabilityInternalSpan

/-! Paper I, §26. Use unmodified differential monomials as rows.
A row label records whether to differentiate and the power of z. -/

open Polynomial
open MvPolynomial (homogeneousComponent homogeneousComponent_of_mem)
namespace FQHEResearch.JainA09MonomialRows
open FQHEResearch
open JainA05LocalRows JainA05Alternant JainA05RowSweep JainA02RelativeIdeal
open JainA05RankStability.Exterior

variable {p q t : ℕ}

abbrev Label := Bool × ℕ

noncomputable def row (b : Label) : Row :=
  if b.1 then (0,X^b.2) else (X^b.2,0)

theorem row_grade (b : Label) : RowGrade (row b) (ordinaryWeight b) := by
  obtain ⟨b,j⟩ := b
  cases b <;> simp [row,ordinaryWeight,RowGrade,coeff_X_pow]

private theorem monomial_mem (b : Bool) (F : ℂ[X]) :
    (if b then (0,F) else (F,0)) ∈ Submodule.span ℂ (Set.range row) := by
  let V := Submodule.span ℂ (Set.range row)
  induction F using Polynomial.induction_on' with
  | add F G hF hG =>
    cases b <;> simpa [Prod.mk_add_mk] using V.add_mem hF hG
  | monomial j c =>
    have h := V.smul_mem c (show row (b,j) ∈ V from Submodule.subset_span ⟨(b,j),rfl⟩)
    cases b <;> simpa [row,Prod.smul_mk,smul_eq_C_mul,C_mul_X_pow_eq_monomial] using h

theorem row_span (R : Row) : R ∈ Submodule.span ℂ (Set.range row) := by
  have h := (Submodule.span ℂ (Set.range row)).add_mem (monomial_mem false R.1)
    (monomial_mem true R.2)
  simpa [Prod.mk_add_mk] using h

noncomputable def det (p : ℕ) (b : Fin (q+1) → Label) : P q := localDet p (row ∘ b)

theorem det_mem (hp : 1 ≤ p) (r : Fin (q+1) → Row)
    (V : Submodule ℂ (P q)) (h : ∀ b : Fin (q+1) → Label, det p b ∈ V) :
    localDet p r ∈ V := by
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (row_span (r i))
  let F := (exchange q p).compMultilinearMap (sweepRows ((chargedVandermonde : P q)^p))
  have he : (fun i => ∑ b ∈ (c i).support, c i b • row b) = r := funext hc
  rw [localDet_exchange hp]
  change F r ∈ V
  rw [← he,F.map_sum_finset (α := fun _ => Label)
    (fun i b => c i b • row b) (fun i => (c i).support)]
  refine V.sum_mem fun b _ => ?_
  rw [F.map_smul_univ (fun i => c i (b i)) (fun i => row (b i))]
  apply V.smul_mem
  have hb := h b
  rw [det,localDet_exchange hp] at hb
  exact hb

theorem det_grade (p : ℕ) (b : Fin (q+1) → Label)
    (h : (∑ i, ordinaryWeight (b i)) + p*(q+1).choose 2 = t+(q+1)) :
    det p b ∈ Ugrade q p t := by
  refine ⟨localDet_mem _ _, ?_⟩
  change MvPolynomial.IsHomogeneous (det p b) t
  intro d hd
  have hm := localDet_coeff_grade p _ _ (fun i => row_grade (b i)) d hd
  rw [← degree_eq_sum] at hm
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  exact Nat.add_right_cancel (hm.symm.trans h)

theorem grade_le (hp : 1 ≤ p) (V : Submodule ℂ (P q))
    (h : ∀ b : Fin (q+1) → Label, Function.Injective b →
      (∑ i, ordinaryWeight (b i)) + p*(q+1).choose 2 = t+(q+1) → det p b ∈ V) :
    Ugrade q p t ≤ V := by
  have hu : U q p ≤ V.comap (homogeneousComponent t) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r,rfl⟩
    apply det_mem hp
    intro b
    rw [Submodule.mem_comap,det]
    by_cases hz : homogeneousComponent t (localDet p (row ∘ b)) = 0
    · rw [hz]
      exact V.zero_mem
    have hg := localDet_grade p t _ (ordinaryWeight ∘ b) (fun i => row_grade (b i)) hz
    rw [localDet_component_eq p t (row ∘ b) (ordinaryWeight ∘ b) (fun i => row_grade (b i)) hz]
    exact h b (localDet_labels_injective p row b (fun he => hz (by rw [he,map_zero]))) hg
  intro f hf
  have hm : homogeneousComponent t f ∈ V := hu hf.1
  rw [homogeneousComponent_of_mem hf.2,if_pos rfl] at hm
  exact hm

end FQHEResearch.JainA09MonomialRows
