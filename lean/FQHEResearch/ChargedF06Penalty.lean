import FQHEResearch.ChargedF04Positive

/-! Positive penalties with any prescribed null space. The quadratic
form is a sum of squares on the quotient. This also works on polynomial
coordinates before imposing a finite flux cutoff. -/

namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal ParticleSupport

noncomputable section
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

def sq (x : ι →₀ ℂ) : ℝ := ∑ i ∈ x.support, Complex.normSq (x i)

theorem sq_nonneg (x : ι →₀ ℂ) : 0 ≤ sq x :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sq_zero (x : ι →₀ ℂ) : sq x = 0 ↔ x = 0 := by
  rw [sq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ x.support
    · exact Complex.normSq_eq_zero.mp (h i hi)
    · exact Finsupp.not_mem_support_iff.mp hi
  · rintro rfl
    simp

theorem sq_on {x : ι →₀ ℂ} {s : Finset ι} (h : x.support ⊆ s) :
    sq x = ∑ i ∈ s, Complex.normSq (x i) := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Finsupp.not_mem_support_iff.mp hi,map_zero]

theorem sq_scale (c : ℂ) (x : ι →₀ ℂ) :
    sq (c • x) = Complex.normSq c * sq x := by
  rw [sq_on (show (c • x).support ⊆ x.support from Finsupp.support_smul),sq,
    Finset.mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, map_mul]

theorem sq_parallelogram (x y : ι →₀ ℂ) :
    sq (x+y) + sq (x-y) = 2*sq x + 2*sq y := by
  classical
  let s := x.support ∪ y.support
  have ha : (x+y).support ⊆ s := Finsupp.support_add
  have hs : (x-y).support ⊆ s := Finsupp.support_sub
  rw [sq_on ha,sq_on hs,sq_on (show x.support ⊆ s from Finset.subset_union_left),
    sq_on (show y.support ⊆ s from Finset.subset_union_right),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.add_apply,Finsupp.sub_apply,Complex.normSq_add,Complex.normSq_sub]
  ring

def quotientCoords (S : Submodule ℂ V) :=
  (Module.Free.chooseBasis ℂ (V ⧸ S)).repr.toLinearMap.comp S.mkQ

theorem quotient_sq (S : Submodule ℂ V) (x : V) :
    sq (quotientCoords S x) = 0 ↔ x ∈ S := by
  rw [sq_zero]
  change (Module.Free.chooseBasis ℂ (V ⧸ S)).repr (S.mkQ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (LinearEquiv.injective _)]
  exact Submodule.Quotient.mk_eq_zero S

def fullPenalty {n : ℕ} (S : Submodule ℂ (P n)) : Positive n where
  value x := sq (quotientCoords S x)
  nonneg _ := sq_nonneg _
  parallelogram x y := by rw [map_add,map_sub,sq_parallelogram]
  scale c x := by rw [map_smul,sq_scale]

theorem fullPenalty_zero {n : ℕ} (S : Submodule ℂ (P n)) (f : P n) :
    (fullPenalty S).value f = 0 ↔ f ∈ S := quotient_sq S f

end
end FQHEResearch.OrderJump
