import FQHEResearch.JainA10SeparationChart
import FQHEResearch.JainA02PhysicalRelative

/-! Polynomial extension of the right side of (A.8) across its
apparent poles, for the actual flux-bounded multivariate input. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F m a : ℕ} {w : Fin (q+1) → ℂ}

def rotor (F : ℕ) (x : ℂ) (n : ℕ) : ℂ[X] :=
  C (x^n) * (1+C x*X)^(F-n)

def orbit (F : ℕ) (w : Fin (q+1) → ℂ) : P q →ₗ[ℂ] ℂ[X] :=
  Finsupp.lsum ℂ fun e : Fin (q+1) →₀ ℕ =>
    LinearMap.toSpanSingleton ℂ ℂ[X] (∏ i, rotor F (w i) (e i))

theorem orbit_monomial (F : ℕ) (w : Fin (q+1) → ℂ)
    (e : Fin (q+1) →₀ ℕ) (c : ℂ) :
    orbit F w (MvPolynomial.monomial e c) = C c * ∏ i, rotor F (w i) (e i) := by
  let v := fun a : Fin (q+1) →₀ ℕ =>
    LinearMap.toSpanSingleton ℂ ℂ[X] (∏ i, rotor F (w i) (a i))
  exact (Finsupp.lsum_single ℂ v e c).trans (smul_eq_C_mul c)

theorem eval_rotor {x t : ℂ} {n : ℕ} (ht : 1+t*x ≠ 0) (hn : n ≤ F) :
    (rotor F x n).eval t = (1+t*x)^F * (chart t x)^n := by
  simp only [rotor, eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X,
    chart, div_pow, mul_comm x t]
  conv => rhs; lhs; rw [← Nat.sub_add_cancel hn, pow_add]
  field_simp
  ring

theorem eval_orbit (f : FluxSpace q F) {t : ℂ} (ht : t ∈ admissible w) :
    (orbit F w f.val).eval t = weight F t w * MvPolynomial.eval (chart t ∘ w) f.val := by
  rw [MvPolynomial.as_sum f.val, map_sum, eval_finset_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  have h (i) : e i ≤ F := (MvPolynomial.monomial_le_degreeOf i he).trans (f.prop i)
  rw [orbit_monomial, eval_mul, eval_C, eval_prod, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (by simp), weight, mul_left_comm _ (MvPolynomial.coeff e f.val),
    ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => eval_rotor (ht i) (h i)

def Channel (m : ℕ) (u : FluxSpace q F) : Prop :=
  raiseFlux Finset.univ u = 0 ∧ zFlux Finset.univ u = weightAt (N:=q) F Finset.univ m • u

theorem Channel.euler {u : FluxSpace q F} (hu : Channel m u) :
    vectorField Finset.univ 1 u.val = MvPolynomial.C (m : ℂ) * u.val := by
  apply JainA02PhysicalSU2.angular_euler_deficit F m
  have hz := congrArg Subtype.val hu.2
  change clusterTwiceZ F Finset.univ u.val = weightAt (N:=q) F Finset.univ m • u.val at hz
  rw [Algebra.smul_def] at hz
  exact hz

theorem Channel.degree {u : FluxSpace q F} (hu : Channel m u)
    {e : Fin (q+1) →₀ ℕ} (he : e ∈ u.val.support) (i : Fin (q+1)) : e i ≤ m := by
  have hd := euler_eigen_degree _ _ _ hu.euler e (MvPolynomial.mem_support_iff.mp he)
  rw [← hd]
  exact Finset.single_le_sum (f:=fun j => e j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- At every node h, each individual monomial of the orbit already
contains the required factor. No cancellation estimate is used. -/
theorem orbit_dvd {u : FluxSpace q F} (hu : Channel m u) (ha : a ≤ F-m)
    (w : Fin (q+1) → ℂ) (h : Fin (q+1)) :
    (1+C (w h)*X)^a ∣ orbit F w u.val := by
  rw [MvPolynomial.as_sum u.val, map_sum]
  apply Finset.dvd_sum
  intro e he
  rw [orbit_monomial]
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ h))
  unfold rotor
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (ha.trans (Nat.sub_le_sub_left (hu.degree he h) F))) _

end
end FQHEResearch.JainA10Separation
