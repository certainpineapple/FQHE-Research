import FQHEResearch.JainA09Pole

/-! Paper I, §28. A finite orthogonal sum of injective images
counts each vector once. -/

namespace FQHEResearch.JainA09OrthogonalSum
open FQHEResearch.JainA02PhysicalHilbert
open Module

variable {N M : ℕ} {ι : Type} [Fintype ι] {V : ι → Submodule ℂ (H N M)}
  (T : ∀ i, V i →ₗ[ℂ] H N M)

noncomputable def collect : (∀ i, V i) →ₗ[ℂ] H N M where
  toFun x := ∑ i, T i (x i)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

theorem collect_eq (x : ∀ i, V i) : collect T x = ∑ i, T i (x i) := rfl

theorem collect_inj (hi : ∀ i, Function.Injective (T i))
    (ho : ∀ i j, i ≠ j → ∀ x y, @inner ℂ _ _ (T i x) (T j y) = 0) :
    Function.Injective (collect T) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  funext i
  apply hi i
  rw [Pi.zero_apply,map_zero]
  apply inner_self_eq_zero (𝕜:=ℂ) |>.mp
  have h := congrArg (fun z => @inner ℂ _ _ (T i (x i)) z) hx
  dsimp only at h
  rw [collect_eq,inner_sum,Finset.sum_eq_single i,inner_zero_right] at h
  · exact h
  · exact fun j _ hji => ho i j hji.symm _ _
  · simp

theorem collect_contains (i : ι) (x : V i) : T i x ∈ LinearMap.range (collect T) := by
  classical
  refine ⟨Pi.single i x,?_⟩
  rw [collect_eq,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,map_zero]
  · simp

theorem count (U : Submodule ℂ (H N M)) (hi : ∀ i, Function.Injective (T i))
    (ho : ∀ i j, i ≠ j → ∀ x y, @inner ℂ _ _ (T i x) (T j y) = 0)
    (hu : ∀ i x, T i x ∈ U)
    (hs : ∀ W : Submodule ℂ (H N M), (∀ i x, T i x ∈ W) → U ≤ W) :
    finrank ℂ U = ∑ i, finrank ℂ (V i) := by
  have he : U = LinearMap.range (collect T) := by
    refine le_antisymm (hs _ (collect_contains T)) ?_
    rintro _ ⟨x,rfl⟩
    exact U.sum_mem (fun i _ => hu i (x i))
  rw [he,LinearMap.finrank_range_of_inj (collect_inj T hi ho),Module.finrank_pi_fintype]

end FQHEResearch.JainA09OrthogonalSum
