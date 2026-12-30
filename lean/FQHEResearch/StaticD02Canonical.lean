import FQHEResearch.StaticD02CF
import FQHEResearch.StaticD02Rank

/-! One fixed family of spinor rows gives the full B.3 subspace at every size.
No nonvanishing assumption on the auxiliary κ of the B.4 argument is needed. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

def canonicalRows (p m q : ℕ) (r : Label m) : chargedPowerLiteralE p m q :=
  ⟨_, chargedB01SpinorRow_mem m ((p*q:ℕ):ℂ) _ _ (canonical_bounds r)⟩

def cfLinear (p m q : ℕ) : Exterior m (q+1) →ₗ[ℂ] Poly (q+1) where
  toFun := rowOutput p m q (canonicalRows p m q)
  map_add' T U := by
    unfold rowOutput chargedQPProjectOnList
    simp only [Submodule.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' z T := by
    unfold rowOutput chargedQPProjectOnList
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.mul_sum, map_mul, mul_assoc]

theorem canonical_projection (p m q : ℕ) (T : Exterior m (q+1)) :
    scaled p m q (projected p m q T) = cfLinear p m q T := by
  have h := arbitrary_projection p chargedBasisF chargedBasisG canonical_bounds T
  rw [canonical_transform] at h
  exact h

theorem canonical_range (p m q : ℕ) :
    cfSpace p m q = (range (cfLinear p m q) : Set _) := by
  ext f
  constructor
  · rintro ⟨D,T,rfl⟩
    obtain ⟨U,hU⟩ := from_rows p m q D T
    exact ⟨U,(canonical_projection p m q U).symm.trans hU⟩
  · rintro ⟨T,rfl⟩
    exact ⟨canonicalRows p m q,T,rfl⟩

theorem canonical_kernel (p m q : ℕ) (hp : 1 ≤ p) :
    scaled p m q '' (ker (S p (q+1) (p*q+m)) : Set _) = (range (cfLinear p m q) : Set _) :=
  (cf_kernel p m q hp).trans (canonical_range p m q)

theorem canonical_injective (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Function.Injective (cfLinear p m q) := by
  intro T U h
  apply projected_injective p m q hp hm
  apply scaled_injective p m q
  rwa [canonical_projection, canonical_projection]

theorem canonical_rank (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Module.finrank ℂ (range (cfLinear p m q)) = Nat.choose (2*m+4) (q+1) := by
  rw [← (LinearEquiv.ofInjective _ (canonical_injective p m q hp hm)).finrank_eq,
    exterior_rank]

end
end FQHEResearch.StaticD02
