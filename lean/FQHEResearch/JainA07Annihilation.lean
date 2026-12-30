import FQHEResearch.JainA07Multiplicity

/-! The square-root normalization in Eq. (81). A spectator state
is represented by its labelled monomial coefficients in the physical
sphere metric. Zero directions give the zero annihilator. -/

open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA08Occupation JainA06

variable {N k p M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (q : Direction k M)
  (A : P k → Polynomial ℂ)

noncomputable def normalization (N : ℕ) (q : Direction k M) : ℂ :=
  (Real.sqrt (((N+1).choose (k+1):ℝ) * ((spin2 q:ℝ)+1) / ‖q.v‖^2) : ℂ)

theorem normalization_square (N : ℕ) :
    conj (normalization N q) * normalization N q =
      ((N+1).choose (k+1):ℂ) * (((spin2 q:ℂ)+1)/Z q) := by
  have hn : 0 ≤ ((N+1).choose (k+1):ℝ) * ((spin2 q:ℝ)+1) / ‖q.v‖^2 := by positivity
  have hz : Z q = (‖q.v‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [normalization,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt hn,hz]
  push_cast
  rw [mul_div_assoc]

noncomputable def annihilate (f : H N M) (w : ℂ) (v : J → Fin (M+1)) : ℂ :=
  normalization N q * affineValue q A (sliceH e v f) w

noncomputable def spectatorInner (x y : (J → Fin (M+1)) → ℂ) :=
  ∑ v, spectatorWeight v * (conj (x v) * y v)

theorem annihilate_pair (f g : H N M) (w : ℂ) :
    spectatorInner (annihilate e q A f w) (annihilate e q A g w) =
      ((N+1).choose (k+1):ℂ) * derivativeContact e q A f g w := by
  rw [spectatorInner,derivativeContact,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [annihilate,annihilate,map_mul,mul_mul_mul_comm (conj (normalization N q)),
    normalization_square,affinePair]
  ring

omit [Fintype J] [DecidableEq J] in
theorem annihilate_absent (hq : q.v = 0) (f : H N M) (w : ℂ) :
    annihilate e q A f w = 0 := by
  funext v
  simp [annihilate,normalization,hq]

variable {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val)
include hf hg

theorem annihilate_integral :
    sphere (fun x t => spectatorInner
      (annihilate e q (differential q) (physicalEquiv N M f) (coord x t))
      (annihilate e q (differential q) (physicalEquiv N M g) (coord x t))) =
    @inner ℂ _ _ (physicalEquiv N M f) (total q (physicalEquiv N M g)) := by
  simp_rw [annihilate_pair]
  exact first_group e q hf hg

theorem annihilate_six_integral (hp : 1 ≤ p) (e₆ : Fin (N+1) ≃ Fin 6 ⊕ J) :
    sphere (fun x t => spectatorInner
      (annihilate e₆ (sixDirection p M) (sixD p M) (physicalEquiv N M f) (coord x t))
      (annihilate e₆ (sixDirection p M) (sixD p M) (physicalEquiv N M g) (coord x t))) =
    @inner ℂ _ _ (physicalEquiv N M f) (total (sixDirection p M) (physicalEquiv N M g)) := by
  simp_rw [annihilate_pair]
  exact first_six hf hg hp e₆

end FQHEResearch.JainA07