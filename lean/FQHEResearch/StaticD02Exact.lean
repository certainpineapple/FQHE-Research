import FQHEResearch.StaticD02Canonical
import FQHEResearch.StaticD02Product

/-! The sphere kernel in wave functions and in unscaled LLL coefficients. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {p m q : ℕ}

theorem all_flux_kernel (p n M : ℕ) :
    ker (S p n M) = (ker (H p n M)).map (lowest p n M).orthogonalProjection.toLinearMap :=
  schur_kernel _ (parent_positive p n M)

theorem parent_eq_iff (x : States p (q+1) (p*q+m)) (T : Exterior m (q+1)) :
    parent p m q T = x ↔ ∀ s,
      wave _ _ (table _ _ _ x) s =
        (∏ e ∈ pairs (q+1), (u e.1 s * v e.2 s - u e.2 s * v e.1 s))^p *
          wave _ _ T.val s := by
  constructor
  · rintro rfl s
    exact parent_product p T s
  · intro h
    apply table_injective p _ _
    apply wave_injective
    ext s
    exact (parent_product p T s).trans (h s).symm

/-- D.4 before projection. The two-level alternating quotient is unique. -/
theorem factorization_iff (hp : 1 ≤ p) (x : States p (q+1) (p*q+m)) :
    x ∈ ker (H p (q+1) (p*q+m)) ↔ ∃! T : Exterior m (q+1), ∀ s,
      wave _ _ (table _ _ _ x) s =
        (∏ e ∈ pairs (q+1), (u e.1 s * v e.2 s - u e.2 s * v e.1 s))^p *
          wave _ _ T.val s := by
  rw [parent_kernel p m q hp]
  constructor
  · rintro ⟨T,rfl⟩
    exact ⟨T,parent_product p T,fun U h => parent_injective p m q ((parent_eq_iff _ U).mpr h)⟩
  · rintro ⟨T,h,_⟩
    exact ⟨T,(parent_eq_iff x T).mpr h⟩

private theorem remove_scale {E V : Type*} [AddCommGroup V] [Module ℂ V]
    (K : Set E) (S : Submodule ℂ V) (f g : E → V) (z : ℂ) (hz : z ≠ 0)
    (hg : ∀ x, g x = z • f x) (h : g '' K = (S : Set V)) :
    f '' K = (S : Set V) := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (S.smul_mem_iff hz).mp
    change z • f x ∈ (S : Set V)
    rw [← h]
    exact ⟨x,hx,hg x⟩
  · intro hv
    have hs : z • v ∈ (S : Set V) := S.smul_mem _ hv
    rw [← h] at hs
    obtain ⟨x,hx,he⟩ := hs
    exact ⟨x,hx,smul_right_injective _ hz ((hg x).symm.trans he)⟩

/-- D.4 after projection. The common B.3 denominator does not affect the image. -/
theorem read_cf_kernel (p m q : ℕ) (hp : 1 ≤ p) :
    read p m q '' (ker (S p (q+1) (p*q+m)) : Set _) = cfSpace p m q := by
  let z : ℂ := (((p*q+m:ℕ):ℂ)+2)^(q+1)
  have hz : z ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show p*q+m+2 ≠ 0 by omega))
  rw [canonical_range]
  refine remove_scale _ _ _ (scaled p m q) z hz ?_ (canonical_kernel p m q hp)
  intro x
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rfl

theorem read_mem_iff (hp : 1 ≤ p) (x : lowest p (q+1) (p*q+m)) :
    x ∈ ker (S p (q+1) (p*q+m)) ↔ read p m q x ∈ cfSpace p m q := by
  rw [← read_cf_kernel p m q hp]
  exact ((read_injective p m q).mem_set_image).symm

end
end FQHEResearch.StaticD02
