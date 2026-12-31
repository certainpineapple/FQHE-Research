import FQHEResearch.JainK01Sphere
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Span.Basic

/-! Paper II, (II.2), (A.1) and (A.2). One-particle matrices on
unbounded monomial labels, indexed by input then output. -/

namespace FQHEResearch.JainK01Rows
open FQHEResearch.JainK01Sphere Polynomial

abbrev Row := ℕ → ℕ → ℂ
abbrev Label := ℕ × Fin 3

noncomputable def fall (r : Fin 3) (b : ℕ) : ℂ :=
  if r.val = 0 then 1 else if r.val = 1 then b else (b : ℂ)*(b-1)

noncomputable def ordinary (l : Label) : Row :=
  fun b x => if x + l.2.val = b + l.1 then fall l.2 b else 0

theorem ordinary_eq (a b x : ℕ) (r : Fin 3) :
    ordinary (a,r) b x =
      ((X : ℂ[X])^a * ((derivative^[r.val]) (X^b))).coeff x := by
  rw [← monomial_one_right_eq_X_pow, ← monomial_one_right_eq_X_pow]
  fin_cases r
  · simp [ordinary,fall,monomial_mul_monomial,coeff_monomial,add_comm,eq_comm]
  · simp only [show (⟨1,by decide⟩ : Fin 3).val = 1 from rfl,Function.iterate_one,
      derivative_monomial,monomial_mul_monomial,coeff_monomial]
    cases b <;> simp [ordinary,fall,derivative_monomial,monomial_mul_monomial,
      coeff_monomial] <;> split_ifs <;> first | omega | rfl
  · simp only [show (⟨2,by decide⟩ : Fin 3).val = 2 from rfl,Function.iterate_succ_apply,
      Function.iterate_zero_apply,derivative_monomial,monomial_mul_monomial,coeff_monomial]
    rcases b with _|⟨_|b⟩
    all_goals
      norm_num [ordinary,fall,Function.iterate_succ_apply,derivative_monomial,
        monomial_mul_monomial,coeff_monomial]
    all_goals split_ifs <;> first | omega | ring

noncomputable def rows : Submodule ℂ Row := Submodule.span ℂ (Set.range ordinary)

theorem ordinary_mem (l : Label) : ordinary l ∈ rows := Submodule.subset_span ⟨l,rfl⟩

/-- Precomposition with multiplication by a power. -/
noncomputable def shift (a : ℕ) : Row →ₗ[ℂ] Row where
  toFun R b := R (b+a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_one (a : ℕ) (r : Fin 3) : shift 1 (ordinary (a,r)) ∈ rows := by
  fin_cases r
  · have he : shift 1 (ordinary (a,0)) = ordinary (a+1,0) := by
      funext b x
      simp [shift,ordinary,fall,add_assoc,add_comm 1]
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact ordinary_mem _
  · have he : shift 1 (ordinary (a,1)) = ordinary (a,0) + ordinary (a+1,1) := by
      funext b x
      simp [shift,ordinary,fall,add_assoc,add_comm 1]
      split_ifs <;> first | omega | ring
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact rows.add_mem (ordinary_mem _) (ordinary_mem _)
  · have he : shift 1 (ordinary (a,2)) = (2 : ℂ) • ordinary (a,1) + ordinary (a+1,2) := by
      funext b x
      simp [shift,ordinary,fall,add_assoc,add_comm 1]
      split_ifs <;> first | omega | ring
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact rows.add_mem (rows.smul_mem _ (ordinary_mem _)) (ordinary_mem _)

theorem shift_mem (a : ℕ) {R : Row} (hR : R ∈ rows) : shift a R ∈ rows := by
  induction a with
  | zero => exact hR
  | succ a ih =>
    have h : rows ≤ rows.comap (shift 1) :=
      Submodule.span_le.mpr (by rintro _ ⟨⟨j,r⟩,rfl⟩; exact shift_one j r)
    have he : shift (a+1) R = shift 1 (shift a R) := by
      funext b x
      change R (b+(a+1)) x = R (b+1+a) x
      rw [add_comm a 1,add_assoc]
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact h ih

noncomputable def projected (M : ℕ) (r : Fin 3) : Row :=
  fun b x => if x+r.val = b then weight M r x else 0

theorem projected_mem (M : ℕ) (r : Fin 3) : projected M r ∈ rows := by
  fin_cases r
  · have he : projected M 0 = ((M+1 : ℂ)*(M+2)) • ordinary (0,0) +
        (-2*(M+1 : ℂ)) • ordinary (1,1) + ordinary (2,2) := by
      funext b x
      simp [projected,weight,ordinary,fall]
      split_ifs with h
      · subst b; ring
      · ring
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact rows.add_mem (rows.add_mem (rows.smul_mem _ (ordinary_mem _))
      (rows.smul_mem _ (ordinary_mem _))) (ordinary_mem _)
  · have he : projected M 1 = (M+1 : ℂ) • ordinary (0,1) + (-1 : ℂ) • ordinary (1,2) := by
      funext b x
      simp [projected,weight,ordinary,fall]
      split_ifs <;> first | omega | (subst b; push_cast; ring) | ring
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact rows.add_mem (rows.smul_mem _ (ordinary_mem _)) (rows.smul_mem _ (ordinary_mem _))
  · have he : projected M 2 = ordinary (0,2) := by
      funext b x
      simp [projected,weight,ordinary,fall]
      split_ifs with h
      · subst b; push_cast; ring
      · rfl
    refine (congrArg (fun A => A ∈ rows) he).mpr ?_
    exact ordinary_mem _

end FQHEResearch.JainK01Rows
