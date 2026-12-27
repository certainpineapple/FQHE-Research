import FQHEResearch.ChargedOriginalRowSpaceBridge
import FQHEResearch.ChargedB01OriginalDimension

namespace FQHEResearch
open scoped BigOperators

/-- Eq. (5), at P=P_s=2(s-1), with a=m+2. -/
noncomputable abbrev chargedLiteralE (m s : ℕ) :=
  chargedOriginalRowSpace m ((2*(s-1):ℕ):ℂ)

noncomputable def chargedLiteralRowEquiv (m s : ℕ) (hs : m+4≤s) :
    (Fin 2 × Fin (m+2)→ℂ) ≃ₗ[ℂ] chargedLiteralE m s :=
  LinearEquiv.ofBijective
    (chargedOriginalRowCoordinates m ((2*(s-1):ℕ):ℂ)
      (chargedB01Kappa (m+2) s) (by rfl))
    (chargedOriginalRowCoordinates_bijective m ((2*(s-1):ℕ):ℂ)
      (chargedB01Kappa (m+2) s) (by rfl)
      (chargedB01Kappa_nonzero (m+2) s (by omega)))

/-- The exterior-coordinate model: one coefficient per s-element subset
of the transported 2(m+2) row basis. The determinant of the row
coordinate matrix represents a decomposable wedge. -/
abbrev chargedLiteralExterior (m s : ℕ) :=
  chargedWedgeIndex (m+2) s→ℂ

noncomputable def chargedLiteralExteriorTensorEquiv (m s : ℕ) :
    chargedLiteralExterior m s≃ₗ[ℂ]chargedAlternatingTensorSpace (m+2) s :=
  (chargedWedgeCoordinateEquiv (m+2) s).symm

noncomputable def chargedLiteralRowsMatrix (m s : ℕ) (hs : m+4≤s)
    (rows : Fin s→chargedLiteralE m s) :
    Matrix (Fin s) (Fin 2 × Fin (m+2)) ℂ :=
  fun i r=>(chargedLiteralRowEquiv m s hs).symm (rows i) r

noncomputable def chargedLiteralWedgeRows (m s : ℕ) (hs : m+4≤s)
    (rows : Fin s→chargedLiteralE m s) : chargedLiteralExterior m s :=
  chargedWedgeCoordinateEquiv (m+2) s
    ⟨chargedWedgeTensor (chargedLiteralRowsMatrix m s hs rows),
      chargedWedgeTensor_alt _⟩

theorem chargedLiteralWedge_tensor (m s : ℕ) (hs : m+4≤s)
    (rows : Fin s→chargedLiteralE m s) :
    chargedLiteralExteriorTensorEquiv m s (chargedLiteralWedgeRows m s hs rows)=
      ⟨chargedWedgeTensor (chargedLiteralRowsMatrix m s hs rows),
        chargedWedgeTensor_alt _⟩ := by
  exact (chargedWedgeCoordinateEquiv (m+2) s).symm_apply_apply _

/-- A subset of the literal Eq. (5) row basis gives its ordinary unit wedge. -/
noncomputable def chargedLiteralWedgeBasisRows (m s : ℕ) (hs : m+4≤s)
    (S : chargedWedgeIndex (m+2) s) : Fin s→chargedLiteralE m s :=
  fun i=>chargedLiteralRowEquiv m s hs
    (fun r=>if chargedWedgeTuple S i=r then 1 else 0)

theorem chargedLiteralWedgeBasis_eval (m s : ℕ) (hs : m+4≤s)
    (S U : chargedWedgeIndex (m+2) s) :
    chargedLiteralWedgeRows m s hs (chargedLiteralWedgeBasisRows m s hs S) U =
      if S=U then 1 else 0 := by
  classical
  have hA : chargedLiteralRowsMatrix m s hs (chargedLiteralWedgeBasisRows m s hs S)=
      fun i r=>if chargedWedgeTuple S i=r then 1 else 0 := by
    ext i r
    exact congrFun ((chargedLiteralRowEquiv m s hs).symm_apply_apply _) r
  change chargedWedgeTensor
      (chargedLiteralRowsMatrix m s hs (chargedLiteralWedgeBasisRows m s hs S))
      (chargedWedgeTuple U)=_
  rw [hA]
  exact chargedWedgeBasisTensor_eval S U

theorem chargedLiteralWedge_span (m s : ℕ) (hs : m+4≤s)
    (v : chargedLiteralExterior m s) :
    v=∑ S : chargedWedgeIndex (m+2) s,
      v S • chargedLiteralWedgeRows m s hs (chargedLiteralWedgeBasisRows m s hs S) := by
  classical
  funext U
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,chargedLiteralWedgeBasis_eval]
  rw [Finset.sum_eq_single U]
  · simp
  · intro S hS hne
    simp [hne]
  · simp

noncomputable def chargedLiteralProjection (m s : ℕ) :
    chargedLiteralExterior m s→ₗ[ℂ]MvPolynomial (Fin s) ℂ :=
  (chargedB01PhysicalMap (m+2) s).comp
    (chargedLiteralExteriorTensorEquiv m s).toLinearMap

theorem chargedLiteralEq12_injective (m s : ℕ) (hs : m+4≤s) :
    Function.Injective (chargedLiteralProjection m s) := by
  exact (chargedB01PhysicalMap_injective (m+2) s (by omega)).comp
    (chargedLiteralExteriorTensorEquiv m s).injective

theorem chargedLiteralProjection_range (m s : ℕ) :
    LinearMap.range (chargedLiteralProjection m s)=
      LinearMap.range (chargedB01PhysicalMap (m+2) s) := by
  ext p
  change (∃ v,chargedLiteralProjection m s v=p) ↔
    (∃ T,chargedB01PhysicalMap (m+2) s T=p)
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨chargedLiteralExteriorTensorEquiv m s v,rfl⟩
  · rintro ⟨T,rfl⟩
    refine ⟨(chargedLiteralExteriorTensorEquiv m s).symm T,?_⟩
    change chargedB01PhysicalMap (m+2) s
      ((chargedLiteralExteriorTensorEquiv m s)
        ((chargedLiteralExteriorTensorEquiv m s).symm T))=_
    rw [LinearEquiv.apply_symm_apply]

theorem chargedLiteralRow_finrank (m s : ℕ) (hs : m+4≤s) :
    Module.finrank ℂ (chargedLiteralE m s)=2*m+4 := by
  rw [←(chargedLiteralRowEquiv m s hs).finrank_eq,Module.finrank_pi_fintype]
  simp [Fintype.card_prod, Nat.mul_add]
  <;> omega

theorem chargedLiteralExterior_finrank (m s : ℕ) :
    Module.finrank ℂ (chargedLiteralExterior m s)=Nat.choose (2*(m+2)) s := by
  rw [(chargedLiteralExteriorTensorEquiv m s).finrank_eq,chargedAlternatingTensorSpace_finrank]

theorem chargedLiteralExterior_zero_above_capacity (m s : ℕ) (hs : 2*(m+2)<s)
    (v : chargedLiteralExterior m s) : v=0 := by
  let e := chargedLiteralExteriorTensorEquiv m s
  apply e.injective
  have hz := chargedAlternatingTensorSpace_zero_above_capacity (m+2) s hs
    (e v).val (e v).property
  have hz' : e v=0 := Subtype.ext hz
  simpa only [map_zero] using hz'

/-- Literal original m=n-2+d and N=2n, no parity assumption in Eq. (12). -/
theorem chargedLiteralCd_finrank (n d : ℕ) (hn : d+2≤n) :
    Module.finrank ℂ (LinearMap.range (chargedLiteralProjection (n-2+d) (2*n))) =
      Nat.choose (2*n+2*d) (2*d) := by
  rw [chargedLiteralProjection_range,show n-2+d+2=n+d by omega]
  exact chargedB01_Cd_finrank n d hn

end FQHEResearch
