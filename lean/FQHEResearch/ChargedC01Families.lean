import FQHEResearch.ChargedC01Parameter
import FQHEResearch.JainA05RowProducts

/-! Polynomial dependence through multiplication and ordered row sweeps. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant

variable {r q : ℕ} {V W Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  {x : Args r → V} {y : Args r → W}

theorem Family.bilinear (hx : Family x) (hy : Family y) (B : V →ₗ[ℂ] W →ₗ[ℂ] Y) :
    Family (fun u => B (x u) (y u)) := by
  induction hx with
  | term h v =>
    simp only [map_smul,LinearMap.smul_apply]
    exact h.smul (hy.map _)
  | add _ _ ia ib =>
    simp only [map_add,LinearMap.add_apply]
    exact ia.add ib

theorem Family.mul {R : Type*} [CommRing R] [Algebra ℂ R] {a b : Args r → R}
    (ha : Family a) (hb : Family b) : Family (fun u => a u * b u) :=
  ha.bilinear hb (LinearMap.mul ℂ R)

theorem fam_prod {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*}
    (S : Finset ι) (a : ι → Args r → R) (h : ∀ i ∈ S, Family (a i)) :
    Family (fun u => ∏ i ∈ S, a i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (fam_const (r:=r) (1:R))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

theorem fam_sum {ι : Type*} (S : Finset ι) (a : ι → Args r → V) (h : ∀ i ∈ S, Family (a i)) :
    Family (fun u => ∑ i ∈ S, a i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (fam_const (r:=r) (0:V))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Regular.fam_C {a : Scalar r} (ha : Regular a) :
    Family (fun u => (C (a u) : P q)) := by
  simpa only [Algebra.smul_def,algebraMap_eq,mul_one] using Family.term ha (1 : P q)

theorem fam_sweep {R : Args r → Fin (q+1) → Row} (h : ∀ a, Family (fun u => R u a))
    (l : List (Fin (q+1))) {f : Args r → P q} (hf : Family f) :
    Family (fun u => sweep (fun a => localRow (R u a) a) l (f u)) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (h a).bilinear ih (rowOperator a)

end FQHEResearch.ChargedC01
