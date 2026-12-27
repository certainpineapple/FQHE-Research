import FQHEResearch.JainA06Projector

/-! A fixed finite list uses exactly the same directions on every
particle number at the given flux. Its coefficients may be any
strictly positive real numbers. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation

structure Term (M : ℕ) where
  k : ℕ
  dir : Direction k M

variable {I : Type} {N k M : ℕ} (L : I → Term M)

def Satisfies (q : Direction k M) (x : H N M) : Prop :=
  ∀ S : Finset (Fin (N+1)), onSubset q S x = 0

def Kernel (x : H N M) : Prop := ∀ i, Satisfies (L i).dir x

variable [Fintype I]

noncomputable def hamiltonian (g : I → ℝ) : H N M →ₗ[ℂ] H N M :=
  ∑ a : I × Finset (Fin (N+1)), (g a.1 : ℂ) • onSubset (L a.1).dir a.2

theorem expectation (g : I → ℝ) (x : H N M) :
    (@inner ℂ _ _ x (hamiltonian L g x)).re =
      ∑ a : I × Finset (Fin (N+1)), g a.1 * ‖onSubset (L a.1).dir a.2 x‖^2 := by
  unfold hamiltonian
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,smul_eq_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,subset_positive]

theorem hamiltonian_zero_iff (g : I → ℝ) (hg : ∀ i, 0 < g i) (x : H N M) :
    hamiltonian L g x = 0 ↔ Kernel L x := by
  constructor
  · intro hz i S
    have he := expectation L g x
    rw [hz,inner_zero_right,Complex.zero_re] at he
    have hn (a : I × Finset (Fin (N+1))) :
        0 ≤ g a.1 * ‖onSubset (L a.1).dir a.2 x‖^2 :=
      mul_nonneg (hg _).le (sq_nonneg _)
    have ht := Finset.single_le_sum (fun a (_ : a ∈ Finset.univ) => hn a)
      (Finset.mem_univ (i,S))
    rw [← he] at ht
    have hx := le_antisymm ht (hn (i,S))
    exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (hg i).ne'))
  · intro h
    simp only [hamiltonian,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    exact fun a _ => by rw [h a.1 a.2,smul_zero]

omit [Fintype I] in
theorem satisfies_self {p : ℕ} (q : Direction k M) {f : FluxSpace k M}
    (hf : Statistics p f.val) :
    Satisfies q (physicalEquiv k M f) ↔ Pass q (physicalEquiv k M f) := by
  constructor
  · intro h
    have hu : (Finset.univ : Finset (Fin (k+1))).card = k+1 := by simp
    exact (full_pass_iff q hf (frame _ hu)).mp
      ((subset_zero_iff _ _ _).mp (h Finset.univ) hu)
  · intro h S
    rw [subset_zero_iff]
    exact fun he => (full_pass_iff q hf (frame S he)).mpr h

omit [Fintype I] in
theorem satisfies_absent (q : Direction k M) (x : H N M) (h : N < k) :
    Satisfies q x := by
  intro S
  have he := Finset.card_le_univ S
  rw [Fintype.card_fin] at he
  rw [subset_zero_iff]
  intro hs
  omega

end FQHEResearch.JainA06
