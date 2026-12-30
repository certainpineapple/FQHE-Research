import FQHEResearch.LaughlinE05Positive
import Mathlib.LinearAlgebra.Dimension.Free

namespace FQHEResearch.LaughlinE05
open Finset Module
open scoped ComplexConjugate
noncomputable section

variable {a L n : ℕ}

def squares (f : Fin n → Module.Dual ℝ (State a L)) : Block a L :=
  fun y x => ∑ i, conj (value (f i) y) * value (f i) x

theorem squares_local (f : Fin n → Module.Dual ℝ (State a L)) : Local (squares f) :=
  ⟨n,f,f,fun _ => 1,fun _ _ => by simp [squares]⟩

theorem squares_diag (f : Fin n → Module.Dual ℝ (State a L)) (x : Ket a L) :
    squares f x x = ((∑ i, Complex.normSq (value (f i) x) : ℝ) : ℂ) := by
  simp only [squares,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

theorem squares_test (f : Fin n → Module.Dual ℝ (State a L)) (x : Ket a L) :
    (squares f x x).re = 0 ↔ ∀ i, value (f i) x = 0 := by
  rw [squares_diag,Complex.ofReal_re,sum_eq_zero_iff_of_nonneg
    (fun _ _ => Complex.normSq_nonneg _)]
  simp [Complex.normSq_eq_zero]

theorem squares_kills (f : Fin n → Module.Dual ℝ (State a L)) (x : Ket a L) :
    Kills (squares f) x ↔ ∀ i, value (f i) x = 0 := by
  constructor
  · exact fun h => (squares_test f x).mp (by rw [h x];rfl)
  · intro h y
    simp [squares,h]

theorem squares_penalty (f : Fin n → Module.Dual ℝ (State a L)) : Penalty (squares f) := by
  intro x
  refine ⟨?_,?_,fun h => (squares_kills f x).mpr ((squares_test f x).mp h)⟩
  · rw [squares_diag];rfl
  · rw [squares_diag,Complex.ofReal_re]
    exact sum_nonneg fun i _ => Complex.normSq_nonneg _

theorem value_zero (f : Module.Dual ℝ (State a L)) (x : Ket a L) :
    value f x = 0 ↔ f x.1 = 0 ∧ f x.2 = 0 := by
  rw [Complex.ext_iff]
  simp [value]

theorem finite_tests {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) :
    ∃ (n : ℕ) (f : Fin n → Module.Dual ℝ V), ∀ x, (∀ i, f i x = 0) ↔ x ∈ S := by
  let B := finBasis ℝ (V ⧸ S)
  refine ⟨_,fun i => (B.coord i).comp S.mkQ,fun x => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero,B.ext_elem_iff]
  simp only [map_zero,Finsupp.zero_apply]
  rfl

theorem local_selector (S : Submodule ℝ (State a L)) :
    ∃ h : Block a L, Local h ∧ Penalty h ∧ ∀ x, Kills h x ↔ InSpace S x := by
  obtain ⟨n,f,hf⟩ := @finite_tests _ _ _ (finite_states a L) S
  refine ⟨squares f,squares_local f,squares_penalty f,fun x => ?_⟩
  rw [squares_kills]
  simp only [value_zero,forall_and,hf,InSpace]

end
end FQHEResearch.LaughlinE05
