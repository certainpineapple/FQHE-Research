import FQHEResearch.ChargedB05Flux

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function
open SingleQP hiding Row

variable {p m q : ℕ}

noncomputable def rotateLow (u : Axis) (D m : ℕ) (r : Row) : Row :=
  let v := rotate u D m (lift r)
  (v.1,v.2.1)

theorem rotateLow_lift (u : Axis) (D m : ℕ) (r : Row) :
    rotate u D m (lift r) = lift (rotateLow u D m r) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [rotate_top]
  cases u <;> simp [orbit,lift]

theorem rotateLow_shell (u : Axis) (hD : 1 ≤ p*q) (r : Row) (hr : r ∈ Shell p m q) :
    rotateLow u (p*q) m r ∈ Shell p m q := by
  have h := (low_physical hr).valid.rotate u
  rw [rotateLow_lift] at h
  exact low_bounds hD _ _ h

theorem electron_det (u : Axis) (p m : ℕ) (R : Fin (q+1) → Row) :
    electron u (p*q+m) (localDet p R) =
      ∑ i,localDet p (update R i (rotateLow u (p*q) m (R i))) := by
  rw [←alt_lift,alt_electron _ _ _ _ _ (jastrow_singlet _ _ _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,rotateLow_lift,replace_lift]

/-- Stability of the unrestricted one-derivative image. No shell
bound is imposed here, even for the lowering generator. -/
theorem U_axis (p m q : ℕ) (u : Axis) :
    U q p ≤ (U q p).comap (electron u (p*q+m)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨R,rfl⟩
  change electron u (p*q+m) (localDet p R) ∈ U q p
  rw [electron_det]
  exact Submodule.sum_mem _ fun _ _=>localDet_mem _ _

theorem ordinary_axis (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (u : Axis) :
    ordinary p m q ≤ (ordinary p m q).comap (electron u (p*q+m)) := by
  apply ordinary_le hp hm
  intro R hR
  rw [Submodule.mem_comap,electron_det]
  apply Submodule.sum_mem
  intro i _
  apply ordinary_mem hp hm
  intro j
  by_cases h : j=i
  · subst j
    rw [update_self]
    exact rotateLow_shell _ (Nat.mul_pos hp (by omega)) _ (hR i)
  · rw [update_of_ne h]
    exact hR j

end FQHEResearch.Exciton
