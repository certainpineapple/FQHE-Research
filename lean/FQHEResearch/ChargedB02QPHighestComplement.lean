import FQHEResearch.ChargedB02QPPhysicalQuadraticBridge
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace FQHEResearch
open Polynomial

/-- Actual bounded affine polynomial coefficient space. -/
noncomputable def chargedQPBoundedPolynomial (d : ℕ) : Submodule ℂ ℂ[X] where
  carrier := {P|chargedCoeffBound d P}
  zero_mem' := by simp [chargedCoeffBound]
  add_mem' := by
    intro P Q hP hQ i hi
    rw [coeff_add,hP i hi,hQ i hi,add_zero]
  smul_mem' := by
    intro c P hP i hi
    rw [Algebra.smul_def,Polynomial.algebraMap_eq,coeff_C_mul,hP i hi,mul_zero]

/-- Full three-conjugate-component polynomial space of degree ≤k
(k=m+2), with the literal coefficient restrictions. -/
noncomputable def chargedQPThreeComponents (k : ℕ) : Submodule ℂ (ℂ[X] × (ℂ[X] × ℂ[X])) :=
  (chargedQPBoundedPolynomial (k+1)).prod
    ((chargedQPBoundedPolynomial (k+1)).prod (chargedQPBoundedPolynomial (k+1)))

noncomputable def chargedQPHighestLinear (k : ℕ) :
    chargedQPThreeComponents k→ₗ[ℂ]chargedQPBoundedPolynomial (k+3) where
  toFun F := ⟨chargedB02HighestC F.val.1 F.val.2.1 F.val.2.2,
    chargedB02HighestC_bound k _ _ _ F.property.1 F.property.2.1 F.property.2.2⟩
  map_add' F G := by
    apply Subtype.ext
    change chargedB02HighestC (F.val.1+G.val.1) (F.val.2.1+G.val.2.1) (F.val.2.2+G.val.2.2)=
      chargedB02HighestC F.val.1 F.val.2.1 F.val.2.2+
      chargedB02HighestC G.val.1 G.val.2.1 G.val.2.2
    unfold chargedB02HighestC
    ring
  map_smul' c F := by
    apply Subtype.ext
    change chargedB02HighestC (c • F.val.1) (c • F.val.2.1) (c • F.val.2.2)=
      c • chargedB02HighestC F.val.1 F.val.2.1 F.val.2.2
    simp only [Algebra.smul_def,Polynomial.algebraMap_eq]
    unfold chargedB02HighestC
    ring

theorem chargedQPHighestLinear_surjective (k : ℕ) (hk : 1≤k) :
    Function.Surjective (chargedQPHighestLinear k) := by
  intro P
  obtain ⟨F0,F1,F2,h0,h1,h2,hC⟩ :=
    chargedB02HighestC_surjective k hk P.val P.property
  refine ⟨⟨(F0,F1,F2),⟨h0,h1,h2⟩⟩,?_⟩
  exact Subtype.ext hC

/-- Exact kernel of the linear highest-C map is the norm-multiplied
lower two-component row subspace, with the lower-degree restrictions.
The corresponding actual chart/normalized row equality was proved
in QPPhysicalQuadraticBridge. -/
theorem chargedQPHighestLinear_kernel_iff (k : ℕ) (F : chargedQPThreeComponents k) :
    F∈LinearMap.ker (chargedQPHighestLinear k) ↔
      ∃ u v : ℂ[X],chargedCoeffBound k u ∧ chargedCoeffBound k v ∧
        F.val.1=u ∧ F.val.2.1=v+X*u ∧ F.val.2.2=X*v := by
  rw [LinearMap.mem_ker]
  rw [Subtype.ext_iff]
  exact chargedB02HighestC_kernel k _ _ _ F.property.1 F.property.2.1 F.property.2.2

/-- For ANY actual linear complement of the lower row subspace,
highest C is an isomorphism onto all polynomials of degree ≤k+2.
The choice of complement does not require an orthogonality basis or
an assumed coordinate recovery statement. This applies to a physical
third-shell complement once chosen by the sphere metric. -/
theorem chargedQPHighestComplement_bijective (k : ℕ) (hk : 1≤k)
    (S : Submodule ℂ (chargedQPThreeComponents k))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear k)=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear k)=⊤) :
    Function.Bijective ((chargedQPHighestLinear k).comp S.subtype) := by
  constructor
  · intro x y hxy
    have he : chargedQPHighestLinear k x.val=chargedQPHighestLinear k y.val := hxy
    have hz : x.val-y.val∈S⊓LinearMap.ker (chargedQPHighestLinear k) := by
      refine ⟨S.sub_mem x.property y.property,LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub,he,sub_self]
    rw [hi,Submodule.mem_bot] at hz
    exact Subtype.ext (sub_eq_zero.mp hz)
  · intro P
    obtain ⟨x,hx⟩ := chargedQPHighestLinear_surjective k hk P
    have hm : x∈S⊔LinearMap.ker (chargedQPHighestLinear k) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,huv⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨u,hu⟩,?_⟩
    have hv0 := LinearMap.mem_ker.mp hv
    change chargedQPHighestLinear k u=P
    rw [←huv,map_add,hv0,add_zero] at hx
    exact hx

noncomputable def chargedQPHighestComplement_equiv (k : ℕ) (hk : 1≤k)
    (S : Submodule ℂ (chargedQPThreeComponents k))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear k)=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear k)=⊤) :
    S≃ₗ[ℂ]chargedQPBoundedPolynomial (k+3) :=
  LinearEquiv.ofBijective ((chargedQPHighestLinear k).comp S.subtype)
    (chargedQPHighestComplement_bijective k hk S hi hs)

/-- Such complements genuinely exist; no dimension equality or
assumed invertibility is needed to construct one. -/
theorem chargedQPHighestComplement_exists (k : ℕ) (hk : 1≤k) :
    ∃ S : Submodule ℂ (chargedQPThreeComponents k),
      IsCompl S (LinearMap.ker (chargedQPHighestLinear k)) ∧
      Function.Bijective ((chargedQPHighestLinear k).comp S.subtype) := by
  classical
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl (LinearMap.ker (chargedQPHighestLinear k))
  refine ⟨S,hS.symm,?_⟩
  exact chargedQPHighestComplement_bijective k hk S hS.symm.inf_eq_bot hS.symm.sup_eq_top

end FQHEResearch
