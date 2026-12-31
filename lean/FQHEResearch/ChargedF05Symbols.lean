import FQHEResearch.ChargedF05Centers
import FQHEResearch.ChargedF05RawFamily

/-! A power sum in the original singleton variables records both the
free variables and every marked root. The same symbol works at all levels. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

abbrev Symbol (k : ℕ) := MvPolynomial (Fin k ⊕ ℕ) ℂ

variable {k j n : ℕ}

def scalar (k j : ℕ) : Symbol k →ₐ[ℂ] (Chart k j → ℂ) :=
  aeval (Sum.elim (fun i q => q.w i) (fun a q => marked q a))

def coeffs (k j : ℕ) := (scalar k j).range

theorem center_mem (i : Fin k) : (fun q => q.w i) ∈ coeffs k j :=
  ⟨X (.inl i),by simp [scalar]⟩

theorem marked_mem (a : ℕ) : (fun q => marked q a) ∈ coeffs k j :=
  ⟨X (.inr a),by simp [scalar]⟩

def powers (n a : ℕ) : V n := ∑ i, X i ^ a

def realize (q : Chart k j) (n : ℕ) : Symbol k →ₐ[ℂ] V n :=
  aeval (Sum.elim (fun i => C (q.w i)) (fun a => C (marked q a) + powers n a))

theorem pin_realize (q : Chart k j) (i : Fin k) (F : Symbol k) :
    pin n (q.w i) (realize q (n+1) F) = realize (push q i) n F := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [realize,pin,chargedResidueHeadSpecialize_C]
  | add F G h g => simp [map_add,h,g]
  | mul_X F a h =>
    rw [map_mul,map_mul,map_mul,h]
    congr 1
    cases a with
    | inl i => simp [realize,pin,push,chargedResidueHeadSpecialize_C]
    | inr a =>
      simp only [realize,aeval_X,Sum.elim_inr,powers,Fin.sum_univ_succ,pin,
        marked_push,map_add,map_sum,map_pow,chargedResidueHeadSpecialize_C,
        chargedResidueHeadSpecialize_X_zero,chargedResidueHeadSpecialize_X_succ,add_assoc]

theorem symmetry (q : Chart k j) (F : Symbol k) (σ : Equiv.Perm (Fin n)) :
    rename σ (realize q n F) = realize q n F := by
  induction F using MvPolynomial.induction_on with
  | C z => simp [realize]
  | add F G h g => simp [map_add,h,g]
  | mul_X F a h =>
    rw [map_mul,map_mul,h]
    congr 1
    cases a with
    | inl i => simp [realize]
    | inr a =>
      simp only [realize,aeval_X,Sum.elim_inr,powers,map_add,rename_C,map_sum,map_pow,rename_X]
      rw [Equiv.sum_comp σ (fun i => (X i : V n)^a)]

theorem reg_realize (n : ℕ) (F : Symbol k) :
    Family (coeffs k j) (fun q => realize q n F) := by
  have hc {f} (h : f ∈ coeffs k j) :
      Family (coeffs k j) (fun q => (C (f q) : V n)) := by
    simpa only [smul_eq_C_mul,mul_one] using Family.scale h (Family.const (1 : V n))
  induction F using MvPolynomial.induction_on with
  | C z => simp only [realize,aeval_C]; exact .const _
  | add F G h g => simp only [map_add]; exact h.add g
  | mul_X F a h =>
    simp only [map_mul]
    apply h.mul
    cases a with
    | inl i => simp only [realize,aeval_X,Sum.elim_inl]; exact hc (center_mem i)
    | inr a =>
      simp only [realize,aeval_X,Sum.elim_inr]
      exact (hc (marked_mem a)).add (.const _)

end FQHEResearch.OrbitalWindow.Mark
