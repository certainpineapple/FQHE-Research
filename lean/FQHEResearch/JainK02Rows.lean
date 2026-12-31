import FQHEResearch.JainK02Sweep

/-! The polynomial realization of the three-level determinant
columns is exact in both directions. -/

open Polynomial
namespace FQHEResearch.JainK02Rows
open JainK01Tensor JainK01Rows JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Local JainK02Sweep JainK02Multiplier JainA02RelativeIdeal JainA02PhysicalDelta

variable {q p t : ℕ}

noncomputable def mono (r : Fin 3) (A : ℂ[X]) : Op :=
  if r = 0 then ⟨A,0,0⟩ else if r = 1 then ⟨0,A,0⟩ else ⟨0,0,A⟩

noncomputable def basis (l : Label) := mono l.2 (X^l.1)

theorem mono_apply (r : Fin 3) (A f : ℂ[X]) :
    applyOp (mono r A) f = A * derivative^[r.val] f := by
  fin_cases r <;> simp [applyOp,chargedQPRowAction,mono,Function.iterate_succ_apply]

theorem matrix_basis (l : Label) : matrix (basis l) = ordinary l := by
  funext b x
  rw [matrix,basis,mono_apply]
  exact (ordinary_eq _ _ _ _).symm

theorem mono_mem (r : Fin 3) (A : ℂ[X]) : matrix (mono r A) ∈ rows := by
  have he : matrix (mono r A) = ∑ j ∈ A.support, A.coeff j • ordinary (j,r) := by
    funext b x
    rw [matrix,mono_apply]
    conv_lhs => rw [A.as_sum_support_C_mul_X_pow]
    simp only [Finset.sum_mul,mul_assoc,Polynomial.finset_sum_coeff,coeff_C_mul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,ordinary_eq]
  rw [he]
  exact rows.sum_mem fun _ _ => rows.smul_mem _ (ordinary_mem _)

theorem matrix_mem (R : Op) : matrix R ∈ rows := by
  have he : matrix R = matrix (mono 0 R.a) + matrix (mono 1 R.b) + matrix (mono 2 R.c) := by
    funext b x
    simp [matrix,mono_apply,applyOp,mono,chargedQPRowAction]
  rw [he]
  exact rows.add_mem (rows.add_mem (mono_mem _ _) (mono_mem _ _)) (mono_mem _ _)

theorem det_mem (hp : 1 ≤ p) (R : Index q → Op) :
    det R (Delta q ^ p) ∈ space q p := by
  rw [space,Submodule.mem_comap,det_coeff,slater_alt hp]
  exact alt_tensor_mem hp _ (fun i => matrix_mem _)

noncomputable def generator (p : ℕ) (a : Index q → Label) : P q := det (basis ∘ a) (Delta q ^ p)

theorem generator_coeff (p : ℕ) (a : Index q → Label) :
    coordinates q (generator p a) = column p a := by
  rw [generator,det_coeff,column,← Function.comp_assoc]
  have he : matrix ∘ basis = ordinary := funext matrix_basis
  rw [he]

theorem graded_span : D q p t ≤ Submodule.span ℂ
    {F | ∃ a : Index q → Label, grade p t a ∧ F = generator p a} := by
  let S := Submodule.span ℂ {F | ∃ a : Index q → Label, grade p t a ∧ F = generator p a}
  have h : graded q p t ≤ S.map (coordinates q) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,_,ha,rfl⟩
    exact ⟨generator p a,Submodule.subset_span ⟨a,ha,rfl⟩,generator_coeff p a⟩
  intro f hf
  obtain ⟨g,hg,he⟩ := h hf
  exact (coordinates_inj q he) ▸ hg

end FQHEResearch.JainK02Rows
