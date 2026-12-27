import FQHEResearch.JainA06Proper

/-! §13. Before adding a k-body term the allowed local physical subspace
is stable under all three generators of the common rotation. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02UnitaryHighestSpan JainA01PhysicalPermutations JainA01LocalStatistics

variable {n p M : ℕ}

theorem proper_vector {a c : ℕ} (ha : a ≤ 2) {S : Finset (Fin (n+1))}
    {o : Fin (n+1)} {f : P n} (hf : f ∈ relativeIdeal o S c) :
    vectorField Finset.univ a f ∈ relativeIdeal o S c := by
  unfold relativeIdeal at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    obtain ⟨r,hr⟩ := vector_product_factor Finset.univ a ha o
      (Finset.mem_univ _) Finset.univ (fun j => ⟨(w j).val,Finset.mem_univ _⟩)
    change vectorField Finset.univ a (relativeGenerator o S w) = relativeGenerator o S w*r at hr
    rw [hr]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨w,rfl⟩)
  | zero => rw [vector_zero]; exact Ideal.zero_mem _
  | add f g _ _ hF hG => rw [vector_add]; exact Ideal.add_mem _ hF hG
  | smul r f hf hF =>
    change vectorField Finset.univ a (r*f) ∈ _
    rw [vector_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ hF)

theorem stats_commute (A : FluxSpace n M →ₗ[ℂ] FluxSpace n M)
    (hA : ∀ σ f, permFlux σ (A f) = A (permFlux σ f)) (f : FluxSpace n M)
    (hs : Statistics p f.val) : Statistics p (A f).val := by
  intro σ
  rw [← permFlux_val,hA,permFlux_of_parity _ hs,map_smul]
  change _ • (A f).val = _
  rw [Algebra.smul_def,algebraMap_eq,map_pow,map_intCast]

noncomputable def beforeFlux (n p M : ℕ) : Submodule ℂ (FluxSpace n M) where
  carrier := {f | Before p f.val}
  zero_mem' := ⟨fun _ => by simp,fun _ _ _ _ _ _ => Ideal.zero_mem _⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨fun σ => ?_,fun S a b c o ho =>
      Ideal.add_mem _ (hf.proper S a b c o ho) (hg.proper S a b c o ho)⟩
    change rename σ (f.val+g.val) = _ * (f.val+g.val)
    rw [map_add,hf.stats σ,hg.stats σ,mul_add]
  smul_mem' := by
    intro r f hf
    refine ⟨fun σ => ?_,fun S a b c o ho => ?_⟩
    · change rename σ (r • f.val) = _ * (r • f.val)
      rw [map_smul,hf.stats σ,mul_smul_comm]
    · change r • f.val ∈ _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (hf.proper S a b c o ho)

noncomputable def beforeSpace (n p M : ℕ) :=
  (beforeFlux n p M).comap (physicalEquiv n M).symm.toLinearMap

theorem before_mem (f : FluxSpace n M) :
    physicalEquiv n M f ∈ beforeSpace n p M ↔ Before p f.val := by
  change (physicalEquiv n M).symm (physicalEquiv n M f) ∈ beforeFlux n p M ↔ _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem before_stable (n p M : ℕ) :
    Stable (transport (raiseFlux Finset.univ)) (beforeSpace n p M) ∧
    Stable (transport (lowerFlux Finset.univ)) (beforeSpace n p M) ∧
    Stable (transport (zFlux Finset.univ)) (beforeSpace n p M) := by
  refine ⟨?_,?_,?_⟩ <;> intro v hv <;>
    obtain ⟨f,rfl⟩ := (physicalEquiv n M).surjective v <;>
    rw [transport_apply,before_mem] <;> rw [before_mem] at hv
  · refine ⟨stats_commute _ permFlux_raise f hv.stats,?_⟩
    intro S a b c o ho
    exact proper_vector (a:=0) (by decide) (hv.proper S a b c o ho)
  · refine ⟨stats_commute _ permFlux_lower f hv.stats,?_⟩
    intro S a b c o ho
    have H := hv.proper S a b c o ho
    change clusterLower M Finset.univ f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ H) (proper_vector (a:=2) (by decide) H)
  · refine ⟨stats_commute _ permFlux_z f hv.stats,?_⟩
    intro S a b c o ho
    have H := hv.proper S a b c o ho
    change clusterTwiceZ M Finset.univ f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ H)
      (Ideal.mul_mem_left _ _ (proper_vector (a:=1) (by decide) H))

end FQHEResearch.JainA06
