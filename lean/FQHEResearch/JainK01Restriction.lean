import FQHEResearch.JainK01Tensor
import FQHEResearch.JainK01Rows
import FQHEResearch.JainA05RankStabilityVandermonde
import FQHEResearch.JainA06Tensor

/-! Paper II, Appendix A. Split off an internal Jastrow factor in
any particle layout, allowing even an empty set of spectators. -/

open MvPolynomial
namespace FQHEResearch.JainK01Restriction
open FQHEResearch
open JainK01Tensor JainK01Rows JainA02RelativeIdeal JainA02PhysicalDelta
open JainA05RowPermutation JainA06
open FQHEResearch.JainA05RankStability.Exterior (Layout front layout_size vander_blocks)

variable {N k : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

theorem internal_factor (p : ℕ) :
    rename (inside e) (Delta k ^ p) ∣ Delta N ^ p := by
  rw [map_pow]
  apply pow_dvd_pow_of_dvd
  let E : Layout (N+1) (k+1) (Fintype.card J) :=
    e.trans ((Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin J)).trans (Equiv.sumComm _ _))
  let σ := (front (layout_size E)).trans E.symm
  have he : (fun i => E.symm (Sum.inr i)) = (inside e : Index k → Index N) := rfl
  have hv := vander_blocks E (layout_size E)
  rw [he,charged_eq_Delta,charged_eq_Delta,Delta_rename] at hv
  have h : rename (inside e) (Delta k) ∣ ((Equiv.Perm.sign σ : ℤ) : P N) * Delta N := by
    rw [show σ = (front (layout_size E)).trans E.symm from rfl,hv]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h' := dvd_mul_of_dvd_right h ((Equiv.Perm.sign σ : ℤ) : P N)
  rw [← mul_assoc,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one,one_mul] at h'
  exact h'

def outside (e : Index N ≃ Index k ⊕ J) (j : J) : Index N := e.symm (Sum.inr j)

def join (e : Index N ≃ Index k ⊕ J) (x : Exp k) (v : J → ℕ) : Exp N :=
  fun i => Sum.elim x v (e i)

noncomputable def extract (e : Index N ≃ Index k ⊕ J) (v : J → ℕ) :
    Coeffs N →ₗ[ℂ] Coeffs k where
  toFun f x := f (join e x v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def localRows (R : Index N → Row) (d : Index N →₀ ℕ) : Index k → Row :=
  fun i => shift (d (inside e i)) (R (inside e i))

theorem tensor_restrict (R : Index N → Row) (v : J → ℕ)
    (f : P k) (d : Index N →₀ ℕ) (c : ℂ) :
    extract e v (applyRows R (rename (inside e) f * monomial d c)) =
      (c * ∏ j, R (outside e j) (d (outside e j)) (v j)) • applyRows (localRows e R d) f := by
  induction f using MvPolynomial.induction_on' with
  | add _ _ h k => rw [map_add,add_mul,map_add,map_add,h,k,map_add,smul_add]
  | monomial a z =>
    funext x
    rw [rename_monomial,monomial_mul,Pi.smul_apply,apply_monomial,smul_eq_mul]
    change applyRows R _ (join e x v) = _
    rw [apply_monomial,← Equiv.prod_comp e.symm,Fintype.prod_sum_type]
    have hi (i) : e.symm (Sum.inl i) = inside e i := rfl
    have ho (j) : e.symm (Sum.inr j) = outside e j := rfl
    have hz (j) : Finsupp.mapDomain (inside e) a (outside e j) = 0 := by
      apply Finsupp.mapDomain_notin_range
      rintro ⟨i,h⟩
      exact Sum.noConfusion (e.symm.injective (show e.symm (Sum.inl i) = e.symm (Sum.inr j) from h))
    have h₁ (i) : join e x v (inside e i) = x i := by simp [join,inside]
    have h₂ (j) : join e x v (outside e j) = v j := by simp [join,outside]
    simp only [hi,ho,Finsupp.add_apply,Finsupp.mapDomain_apply (inside e).injective,hz,
      zero_add,h₁,h₂,localRows,shift,LinearMap.coe_mk,AddHom.coe_mk]
    ring

end FQHEResearch.JainK01Restriction
