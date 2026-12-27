import FQHEResearch.ChargedB02QPOriginalBranches

namespace FQHEResearch
open Polynomial
open JainSphereChart JainSphereProjectionActual

noncomputable def chargedQPSphereDen (r s : ℕ) : ℂ :=
  ((r:ℂ)+(s:ℂ)+2)*((r:ℂ)+(s:ℂ)+3)

/-- Exact common-denominator removal on the actual sphere projection
matches the U² monomial coefficient, where M=r+s+2. -/
theorem chargedQPPhysicalUU_scaled (r s : ℕ) :
    chargedQPAffineUU ((r+s+2:ℕ):ℂ) (X^s)=
      C (chargedQPSphereDen r s*
        projectedCoeff r s (fun x φ=>star (hol 2 0 x φ)*hol (r+2) s x φ))*X^s := by
  rw [chargedQPAffineUU_monomial,actual_projection_uu]
  have hreal : (((r+s+2:ℕ):ℝ)-(s:ℝ))*(((r+s+2:ℕ):ℝ)-(s:ℝ)-1)=
      (((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))*
      ((((r:ℝ)+1)*((r:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) := by
    push_cast
    have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
    have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
    field_simp [h2,h3]
    <;> ring
  have he := congrArg Complex.ofReal hreal
  unfold chargedQPSphereDen
  push_cast at he
  push_cast
  rw [he]

/-- Exact mixed U,V coefficient from actual sphere projection. -/
theorem chargedQPPhysicalUV_scaled (r s : ℕ) :
    chargedQPAffineUV ((r+s+2:ℕ):ℂ) (X^(s+1))=
      C (chargedQPSphereDen r s*
        projectedCoeff r s (fun x φ=>star (hol 1 1 x φ)*hol (r+1) (s+1) x φ))*X^s := by
  rw [chargedQPAffineUV_monomial,show s+1-1=s by omega,actual_projection_uv]
  have hreal : ((s+1:ℕ):ℝ)*(((r+s+2:ℕ):ℝ)-((s+1:ℕ):ℝ))=
      (((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))*
      ((((r:ℝ)+1)*((s:ℝ)+1))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) := by
    push_cast
    have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
    have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
    field_simp [h2,h3]
    <;> ring
  have he := congrArg Complex.ofReal hreal
  unfold chargedQPSphereDen
  push_cast at he
  push_cast
  rw [he]

/-- Exact V² monomial coefficient from actual sphere projection. -/
theorem chargedQPPhysicalVV_scaled (r s : ℕ) :
    chargedQPAffineVV (X^(s+2))=
      C (chargedQPSphereDen r s*
        projectedCoeff r s (fun x φ=>star (hol 0 2 x φ)*hol r (s+2) x φ))*X^s := by
  rw [chargedQPAffineVV_monomial,show s+2-2=s by omega,actual_projection_vv]
  have hreal : ((s+2:ℕ):ℝ)*(((s+2:ℕ):ℝ)-1)=
      (((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))*
      ((((s:ℝ)+1)*((s:ℝ)+2))/(((r:ℝ)+(s:ℝ)+2)*((r:ℝ)+(s:ℝ)+3))) := by
    push_cast
    have h2 : (r:ℝ)+(s:ℝ)+2≠0 := by positivity
    have h3 : (r:ℝ)+(s:ℝ)+3≠0 := by positivity
    field_simp [h2,h3]
    <;> ring
  have he := congrArg Complex.ofReal hreal
  unfold chargedQPSphereDen
  push_cast at he
  push_cast
  rw [he]

/-- Exact normalized physical lower-row relation of the highest-C
kernel. Multiplication by the spinor norm restores an ordinary
single-conjugate row; the common scalar between quadratic and
linear normalized projections is M+1. -/
theorem chargedQPSecondPhysical_kernel_row (M : ℂ) (u v : ℂ[X]) :
    chargedQPSecondPhysicalA M u (v+X*u) (X*v)=
      C (M+1)*(C (M-1)*u-X*u.derivative+v.derivative) ∧
    chargedQPSecondPhysicalB M u (v+X*u) (X*v)=C (M+1)*(v-X*u) ∧
    chargedB02HighestC u (v+X*u) (X*v)=0 := by
  constructor
  · simp only [chargedQPSecondPhysicalA,derivative_add,derivative_mul,derivative_X,derivative_one,
      map_mul,map_add,map_sub,map_ofNat,map_one,mul_zero,zero_mul,zero_add,add_zero]
    ring
  constructor
  · simp only [chargedQPSecondPhysicalB,derivative_add,derivative_mul,derivative_X,
      map_mul,map_add,map_sub,map_ofNat,map_one]
    ring
  · unfold chargedB02HighestC
    ring

/-- Unit spinor norm in the actual sphere chart, not an abstract
algebraic relation. -/
theorem chargedQPSphere_spinor_norm (x φ : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    star (hol 1 0 x φ)*hol 1 0 x φ+star (hol 0 1 x φ)*hol 0 1 x φ=1 := by
  rw [anti_u,anti_v]
  change chartMode (1+1) (0+0) 0 x φ+chartMode (0+0) (1+1) 0 x φ=1
  unfold chartMode
  rw [radialAmp_even 1 0 x hx hx1,radialAmp_even 0 1 x hx hx1]
  simp [JainSphereAngular.angularMode]
  <;> ring

/-- Actual pointwise relation of lower components and the quadratic
norm-multiplied components on sphere. The exact algebraic highest-C
kernel is therefore physically the genuine lower row functions. -/
theorem chargedQPSphere_lower_norm_relation (x φ : ℝ) (hx : 0≤x) (hx1 : x≤1)
    (f g : ℂ) :
    (star (hol 1 0 x φ))^2*(hol 1 0 x φ*f)+
      (star (hol 1 0 x φ)*star (hol 0 1 x φ))*(hol 1 0 x φ*g+hol 0 1 x φ*f)+
      (star (hol 0 1 x φ))^2*(hol 0 1 x φ*g)=
      star (hol 1 0 x φ)*f+star (hol 0 1 x φ)*g := by
  calc
    _ = (star (hol 1 0 x φ)*f+star (hol 0 1 x φ)*g)*
          (star (hol 1 0 x φ)*hol 1 0 x φ+star (hol 0 1 x φ)*hol 0 1 x φ) := by ring
    _ = _ := by rw [chargedQPSphere_spinor_norm x φ hx hx1,mul_one]

end FQHEResearch
