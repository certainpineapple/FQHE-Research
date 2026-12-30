import FQHEResearch.JainA07Comparison

/-! Restriction by matrix elements to the four-fermion sector.
The compression uses the physical sphere inner product. -/

namespace FQHEResearch.JainA07
open JainA01LocalStatistics JainA01PhysicalPermutations
open JainA02PhysicalHilbert JainA02PhysicalH0 JainA06

noncomputable def fermions : Submodule ℂ State :=
  ⨅ σ : Equiv.Perm (Fin 4), LinearMap.ker
    (permH σ - ((Equiv.Perm.sign σ:ℤ):ℂ) • LinearMap.id)

theorem fermions_mem (x : State) :
    x ∈ fermions ↔ JainA08Occupation.Statistics 2 (polynomial x).val := by
  obtain ⟨f,rfl⟩ := (physicalEquiv 3 6).surjective x
  rw [polynomial,LinearEquiv.symm_apply_apply]
  simp only [fermions,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
  constructor
  · intro h σ
    have he := h σ
    rw [permH,transport_apply,← map_smul] at he
    rw [← permFlux_val,(physicalEquiv 3 6).injective he]
    change _ • f.val = _
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_intCast,
      show (2:ℕ)-1=1 by decide,pow_one]
  · intro h σ
    rw [permH,transport_apply,permFlux_of_parity f h,map_smul,
      show (2:ℕ)-1=1 by decide,pow_one]

noncomputable def witness : fermions :=
  ⟨physicalEquiv _ _ exampleFour,by
    rw [fermions_mem,polynomial,LinearEquiv.symm_apply_apply]
    exact example_stats⟩

noncomputable def compress (T : State →ₗ[ℂ] State) : fermions →ₗ[ℂ] fermions :=
  fermions.orthogonalProjection.toLinearMap.comp (T.comp fermions.subtype)

theorem compress_inner (T : State →ₗ[ℂ] State) (x y : fermions) :
    @inner ℂ _ _ x (compress T y) = @inner ℂ _ _ x.val (T y.val) :=
  fermions.inner_orthogonalProjection_eq_of_mem_left x (T y.val)

def Hermitian (A : fermions →ₗ[ℂ] fermions) : Prop :=
  ∀ x y, @inner ℂ _ _ (A x) y = @inner ℂ _ _ x (A y)

theorem compress_symmetric {T : State →ₗ[ℂ] State}
    (hT : ∀ x y, @inner ℂ _ _ (T x) y = @inner ℂ _ _ x (T y)) : Hermitian (compress T) := by
  intro x y
  change @inner ℂ _ _ (fermions.orthogonalProjection (T x.val)) y = _
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,compress_inner,hT]

theorem all_symmetric : Hermitian (compress allH) := by
  apply compress_symmetric
  intro x y
  rw [allH_sum,allH_sum,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro S _
  unfold allPart
  split
  · exact low_symmetric _ _ _
  · simp

theorem red_symmetric : Hermitian (compress redH) := by
  apply compress_symmetric
  intro x y
  rw [redH_sum,redH_sum,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [redPart,LinearMap.add_apply,inner_add_left,inner_add_right,subset_symmetric]

end FQHEResearch.JainA07