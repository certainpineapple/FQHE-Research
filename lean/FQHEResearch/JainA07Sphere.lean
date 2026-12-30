import FQHEResearch.JainA07Angular

/-! Eq. (103) with the normalized area measure dx dt. Here
x = (1−cos θ)/2 and the azimuth is 2πt. The homogeneous expression
has a finite value at the south pole as well. -/

open intervalIntegral
open scoped Interval ComplexConjugate
namespace FQHEResearch.JainA07

attribute [local fun_prop] Complex.continuous_conj

noncomputable def amplitude (n s : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x ^ s * Real.sqrt (1-x) ^ (n-s)

noncomputable def sectionValue (n : ℕ) (f : ℕ → ℂ) (x t : ℝ) : ℂ :=
  angular n (fun s => amplitude n s x * f s) t

noncomputable def sphere (F : ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, ∫ t in (0:ℝ)..1, F x t

theorem amplitude_sq (n s : ℕ) {x : ℝ} (hx : x ∈ [[(0:ℝ),1]]) :
    amplitude n s x * amplitude n s x = x^s * (1-x)^(n-s) := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  rw [← sq,amplitude,mul_pow,pow_right_comm,pow_right_comm (Real.sqrt (1-x)),
    Real.sq_sqrt hx.1,Real.sq_sqrt (sub_nonneg.mpr hx.2)]

theorem amplitude_pair (n s : ℕ) {x : ℝ} (hx : x ∈ [[(0:ℝ),1]]) (u v : ℂ) :
    conj ((amplitude n s x:ℂ) * u) * (amplitude n s x * v) =
      ((x^s * (1-x)^(n-s) : ℝ) : ℂ) * (conj u * v) := by
  rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← Complex.ofReal_mul,amplitude_sq _ _ hx]

theorem sphere_pair (n : ℕ) (f g : ℕ → ℂ) :
    ((n:ℂ)+1) * sphere (fun x t => conj (sectionValue n f x t) * sectionValue n g x t) =
      ∑ s ∈ Finset.range (n+1), ((n.choose s:ℂ))⁻¹ * (conj (f s) * g s) := by
  simp only [sphere,sectionValue,angular_pair]
  rw [integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    have h : s ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    rw [integral_congr (fun x hx => amplitude_pair n s hx (f s) (g s)),
      integral_mul_const,integral_ofReal,← mul_assoc]
    have hc := congrArg Complex.ofReal (radial_choose n s h)
    push_cast at hc
    rw [← hc]
    rfl
  · intros
    apply Continuous.intervalIntegrable
    unfold amplitude
    fun_prop

end FQHEResearch.JainA07