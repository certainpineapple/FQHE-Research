import FQHEResearch.ChargedB01ChartLinearIntegral

open MeasureTheory
open scoped BigOperators Interval
namespace FQHEResearch
open JainSphereProjectionActual JainSphereChart

noncomputable def chargedB01ChartIntegral (f : ℝ→ℝ→ℂ) : ℂ :=
  chartInner (fun _ _=>1) f

/-- Explicit iterated normalized sphere integration over every particle.
No claim of arbitrary nonintegrable Fubini is made. -/
noncomputable def chargedB01TensorIntegral : (n : ℕ)→
    ((Fin n→ℝ)→(Fin n→ℝ)→ℂ)→ℂ
  | 0,f=>f (Fin.elim0) (Fin.elim0)
  | n+1,f=>chargedB01ChartIntegral
      (fun x φ=>chargedB01TensorIntegral n (fun y ψ=>f (Fin.cons x y) (Fin.cons φ ψ)))

theorem chargedB01ChartIntegral_Cmul (c : ℂ) (f : ℝ→ℝ→ℂ) :
    chargedB01ChartIntegral (fun x φ=>c*f x φ)=c*chargedB01ChartIntegral f := by
  unfold chargedB01ChartIntegral chartInner
  simp only [star_one,one_mul,intervalIntegral.integral_const_mul]
  simp_rw [mul_div_assoc,intervalIntegral.integral_const_mul]

theorem chargedB01TensorIntegral_Cmul (n : ℕ) (c : ℂ)
    (f : (Fin n→ℝ)→(Fin n→ℝ)→ℂ) :
    chargedB01TensorIntegral n (fun x φ=>c*f x φ)=c*chargedB01TensorIntegral n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chargedB01TensorIntegral,ih,chargedB01ChartIntegral_Cmul]

/-- Actual independent chart integration factors exactly over
all particles; even for the zero-particle scalar convention. -/
theorem chargedB01TensorIntegral_product (n : ℕ) (f : Fin n→ℝ→ℝ→ℂ) :
    chargedB01TensorIntegral n (fun x φ=>∏ i,f i (x i) (φ i))=
      ∏ i,chargedB01ChartIntegral (f i) := by
  induction n with
  | zero => simp [chargedB01TensorIntegral]
  | succ n ih =>
    rw [chargedB01TensorIntegral]
    conv_rhs => rw [Fin.prod_univ_succ]
    have h (x φ : ℝ) : chargedB01TensorIntegral n
        (fun (y ψ : Fin n→ℝ)=>∏ i : Fin (n+1),
          f i ((show Fin (n+1)→ℝ from Fin.cons x y) i)
            ((show Fin (n+1)→ℝ from Fin.cons φ ψ) i))=
        (∏ i : Fin n,chargedB01ChartIntegral (f i.succ))*f 0 x φ := by
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [chargedB01TensorIntegral_Cmul,ih (fun i=>f i.succ),mul_comm]
    simp_rw [h,chargedB01ChartIntegral_Cmul]
    ring

theorem chargedB01ChartIntegral_overlap (r s R S : ℕ) (k K : ℤ) :
    chargedB01ChartIntegral (fun x φ=>star (chartMode r s k x φ)*chartMode R S K x φ)=
      chartInner (chartMode r s k) (chartMode R S K) := by
  unfold chargedB01ChartIntegral chartInner
  simp

/-- Finite tensor-product mode overlap is the product of actual
sphere inner products, with all normalizations unchanged. -/
theorem chargedB01TensorIntegral_overlap (n : ℕ)
    (r s R S : Fin n→ℕ) (k K : Fin n→ℤ) :
    chargedB01TensorIntegral n
      (fun x φ=>star (∏ i,chartMode (r i) (s i) (k i) (x i) (φ i))*
        (∏ i,chartMode (R i) (S i) (K i) (x i) (φ i))) =
      ∏ i,chartInner (chartMode (r i) (s i) (k i)) (chartMode (R i) (S i) (K i)) := by
  simp only [star_prod,←Finset.prod_mul_distrib]
  let f : Fin n→ℝ→ℝ→ℂ := fun i x φ=>
    star (chartMode (r i) (s i) (k i) x φ)*chartMode (R i) (S i) (K i) x φ
  change chargedB01TensorIntegral n (fun x φ=>∏ i, f i (x i) (φ i))=_
  rw [chargedB01TensorIntegral_product n f]
  unfold f
  simp_rw [chargedB01ChartIntegral_overlap]

end FQHEResearch
