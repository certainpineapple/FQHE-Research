import FQHEResearch.JainA05RankStabilityClosure
import FQHEResearch.JainA02RelativeOrderExact

/-! Removing a symmetric denominator nonzero at the origin. Truncate
the geometric series separately in each homogeneous degree of f. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02RelativeOrderExact JainA02HighestWeightDegree
open JainA05LocalRows JainA05Closure JainA05RankStability.Exterior

variable {q p : ℕ} {a f G : P q}

theorem order_power (h : eval 0 a = 0) (n : ℕ) (f : P q) :
    orderAtLeast Finset.univ n (a^n * f) := by
  have h1 : orderAtLeast Finset.univ 1 a := by
    rw [eval_zero,constantCoeff_eq] at h
    intro d hd
    by_contra hn
    have hz : d = 0 := by
      ext i
      have hi : d i ≤ subsetDegree Finset.univ d :=
        Finset.single_le_sum (f:=fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [Finsupp.zero_apply]
      omega
    exact hd (hz.symm ▸ h)
  induction n with
  | zero => exact order_any _ _
  | succ n ih =>
    rw [pow_succ,mul_right_comm _ a]
    exact order_mul _ n 1 _ _ ih h1

theorem saturation (hp : 1 ≤ p) (hs : ∀ σ : Equiv.Perm (Fin (q+1)), rename σ G = G)
    (hc : eval 0 G ≠ 0) (hf : G * f ∈ U q p) : f ∈ U q p := by
  let a := (1 : P q) - C ((eval 0 G)⁻¹) * G
  have ha : eval 0 a = 0 := by simp only [a,map_sub,map_one,map_mul,eval_C,inv_mul_cancel₀ hc,sub_self]
  have hr (σ : Equiv.Perm (Fin (q+1))) : rename σ a = a := by
    simp [a,hs σ]
  have hu (n : ℕ) : f - a^n * f ∈ U q p := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he : f - a^(n+1) * f = C ((eval 0 G)⁻¹) * (G*f) + a * (f - a^n*f) := by
        rw [pow_succ]
        unfold a
        ring
      rw [he,← smul_eq_C_mul]
      exact (U q p).add_mem ((U q p).smul_mem _ hf) (U_symmetric_mul hp ih a hr)
  rw [← sum_homogeneousComponent f]
  apply Submodule.sum_mem
  intro n _
  have hz : homogeneousComponent n (a^(n+1)*f) = 0 := by
    apply homogeneousComponent_eq_zero'
    intro d hd he
    have hl := order_power ha (n+1) f d (mem_support_iff.mp hd)
    change n+1 ≤ ∑ i, d i at hl
    rw [← degree_eq_sum,he] at hl
    omega
  have hh := (component_U n hp (hu (n+1))).1
  rwa [map_sub,hz,sub_zero] at hh

end FQHEResearch.ChargedC01
