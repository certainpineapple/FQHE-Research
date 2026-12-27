import FQHEResearch.StaticD01Tensor
import FQHEResearch.StaticD01Sphere

/-! The statistical two-level Hilbert space, with the product sphere inner product. -/

namespace FQHEResearch.StaticD01
open LinearMap MeasureTheory
noncomputable section

/-- The exchange character is −(−1)^p. -/
def sector (p n M : ℕ) : Submodule ℂ (Table n M) where
  carrier := {T | ∀ r (i j : Fin n), i ≠ j →
    T (r ∘ Equiv.swap i j) = -(-1 : ℂ)^p * T r}
  zero_mem' := by intro r i j _; simp
  add_mem' := by
    intro T U ht hu r i j hij
    simp only [Pi.add_apply, ht r i j hij, hu r i j hij, mul_add]
  smul_mem' := by
    intro k T ht r i j hij
    simp only [Pi.smul_apply, smul_eq_mul, ht r i j hij, mul_left_comm]

def embed (p n M : ℕ) : sector p n M →ₗ[ℂ] Lp ℂ 2 (sphere n) :=
  physicalMap n M ∘ₗ (sector p n M).subtype

abbrev States (p n M : ℕ) := range (embed p n M)

def coordinates (p n M : ℕ) : sector p n M ≃ₗ[ℂ] States p n M :=
  LinearEquiv.ofInjective _ ((physicalMap_injective n M).comp (sector p n M).subtype_injective)

def table (p n M : ℕ) : States p n M →ₗ[ℂ] Table n M :=
  (sector p n M).subtype ∘ₗ (coordinates p n M).symm.toLinearMap

variable {p n M : ℕ}

theorem physical_inner (x y : States p n M) :
    @inner ℂ _ _ x y =
    ∫ t, wave n M (table p n M y) t * star (wave n M (table p n M x) t) ∂sphere n := by
  obtain ⟨a,rfl⟩ := (coordinates p n M).surjective x
  obtain ⟨b,rfl⟩ := (coordinates p n M).surjective y
  simp only [table, comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact sphere_inner _ _

/-- All labelled LLL test monomials, including spectators. -/
def lowMode (M : ℕ) (r : Fin n → Fin (M+1)) : SphereField n :=
  ∏ i, u i ^ (M - (r i).val) * v i ^ (r i).val

def overlap (p n M : ℕ) : States p n M →ₗ[ℂ] ((Fin n → Fin (M+1)) → ℂ) :=
  LinearMap.pi fun r => innerₛₗ ℂ (realization n (lowMode M r)) ∘ₗ (States p n M).subtype

/-- The orthogonal complement of states invisible to every LLL coefficient. -/
def lowest (p n M : ℕ) := (ker (overlap p n M))ᗮ

theorem fixed_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [AddCommGroup F] [Module ℂ F] (L : E →ₗ[ℂ] F)
    (y : E) (x : (ker L)ᗮ) :
    (ker L)ᗮ.orthogonalProjection y = x ↔ L y = L x := by
  have h : (ker L)ᗮ.orthogonalProjection y - x =
      (ker L)ᗮ.orthogonalProjection (y - x) := by
    rw [map_sub, Submodule.orthogonalProjection_mem_subspace_eq_self]
  rw [← sub_eq_zero, h, Submodule.orthogonalProjection_eq_zero_iff,
    Submodule.orthogonal_orthogonal, mem_ker, map_sub, sub_eq_zero]

theorem fixed_LLL (y : States p n M) (x : lowest p n M) :
    (lowest p n M).orthogonalProjection y = x ↔ overlap p n M y = overlap p n M x :=
  fixed_map (overlap p n M) y x

def H (p n M : ℕ) : States p n M →ₗ[ℂ] States p n M := contact (table p n M) p

def S (p n M : ℕ) := schur (lowest p n M) (H p n M)

theorem H_positive (p n M : ℕ) (hM : 0 < M) : Positive (H p n M) :=
  contact_positive _ _ hM

/-- D.1–D.3, with all LLL amplitudes fixed and the high block unrestricted. -/
theorem physical_minimum (hM : 0 < M) (x : lowest p n M) :
    IsLeast {r : ℝ | ∃ y : States p n M, overlap p n M y = overlap p n M x ∧
      sphereEnergy p (table p n M y) = r} (energy (S p n M) x) := by
  simpa only [fixed_LLL] using sphere_minimum (table p n M) _ p hM x

theorem physical_kernel (p n M : ℕ) (hM : 0 < M) :
    ker (S p n M) = (ker (H p n M)).map (lowest p n M).orthogonalProjection.toLinearMap :=
  schur_kernel _ (H_positive p n M hM)

end
end FQHEResearch.StaticD01
