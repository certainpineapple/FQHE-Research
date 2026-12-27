import FQHEResearch.JainA05Closure
import FQHEResearch.JainA05LocalOrdersRaise

/-! Paper I, §9 and A10. The quadratic differential part of lowering
preserves the unrestricted row span before exchange projection. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxOperators JainA02PhysicalSU2
open JainA02OperatorDeterminant JainA05RowSweep JainA05LocalRows JainA05RowSpan

variable {q : ℕ}

noncomputable def quadraticRow (r : Row) : Row :=
  let z := (Polynomial.X : Polynomial ℂ)
  (z^2 * r.1.derivative, z^2 * r.2.derivative - Polynomial.C 2 * z * r.2)

theorem quadratic_lift (i : Fin (q+1)) (a : Polynomial ℂ) :
    vectorField Finset.univ 2 (chargedLiftRow i a) =
      X i^2 * chargedLiftRow i a.derivative := by
  unfold vectorField
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), chargedPartial_lift_same]
  intro j _ hn
  rw [chargedPartial_lift_other j i hn.symm, mul_zero]

theorem quadratic_row (r : Row) (i : Fin (q+1)) (f : P q) :
    vectorField Finset.univ 2 (localRow r i f) =
      localRow r i (vectorField Finset.univ 2 f) + localRow (quadraticRow r) i f := by
  have hx : chargedLiftRow i Polynomial.X = X i := by simp [chargedLiftRow]
  have hx2 : chargedLiftRow i (Polynomial.X^2) = X i^2 := by simp [chargedLiftRow]
  simp only [localRow_apply,chargedRowAt,vector_add,vector_mul,quadratic_lift,
    JainA02ClusterLie.partial_vector _ _ i (Finset.mem_univ _),quadraticRow,
    chargedLiftRow_sub,chargedLiftRow_mul,hx,hx2,chargedLiftRow_C]
  rw [map_ofNat]
  norm_num
  ring

private theorem quadratic_product (f g : P q)
    (hf : f ∣ vectorField Finset.univ 2 f) (hg : g ∣ vectorField Finset.univ 2 g) :
    f*g ∣ vectorField Finset.univ 2 (f*g) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b, ?_⟩
  rw [vector_mul,ha,hb]
  ring

theorem quadratic_delta (q p : ℕ) :
    (chargedVandermonde : P q)^p ∣ vectorField Finset.univ 2 (chargedVandermonde^p) := by
  have h : (chargedVandermonde : P q) ∣ vectorField Finset.univ 2 chargedVandermonde := by
    unfold chargedVandermonde
    generalize (Finset.univ : Finset (Fin (q+1) × Fin (q+1))).filter (fun e => e.1 < e.2) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [Finset.prod_insert he]
      exact quadratic_product _ _
        (vector_diff_factor Finset.univ 2 le_rfl e.1 e.2 (Finset.mem_univ _) (Finset.mem_univ _)) ih
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ]; exact quadratic_product _ _ ih h

theorem quadratic_sweep (p : ℕ) (r : Fin (q+1) → Row) :
    vectorField Finset.univ 2 (sweepRows (chargedVandermonde^p) r) ∈
      rowSpan (chargedVandermonde^p) := by
  let V := vectorLinear (N:=q) Finset.univ 2
  let F := fun i => localRow (r i) i
  let D := fun i => rowOperator i (quadraticRow (r i))
  let H : P q := chargedVandermonde^p
  have h (i) (f : P q) : V (F i f) = F i (V f) + D i f := quadratic_row _ _ _
  change V (sweep F (List.finRange (q+1)) H) ∈ rowSpan H
  rw [sweep_commutator V F D _ (List.nodup_finRange _) h]
  apply Submodule.add_mem
  · obtain ⟨g,hg⟩ := quadratic_delta q p
    rw [show V H = g*H from hg.trans (mul_comm _ _)]
    exact input_mul_mem g r H
  · apply Submodule.sum_mem
    intro i _
    have ht := sweep_mem H (Function.update r i (quadraticRow (r i)))
    rw [sweepRows_apply,assign_update] at ht
    exact ht

theorem quadratic_span {p : ℕ} {f : P q} (hf : f ∈ rowSpan (chargedVandermonde^p)) :
    vectorField Finset.univ 2 f ∈ rowSpan (chargedVandermonde^p) := by
  change vectorLinear Finset.univ 2 f ∈ _
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    exact quadratic_sweep p r
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g _ _ ih ik => rw [map_add]; exact Submodule.add_mem _ ih ik
  | smul c f _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

end FQHEResearch.JainA10Separation
