import FQHEResearch.ChargedB02QPSphereFamily

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedB02QPAllTensors (h a : ℕ) (S : chargedB02HighIndex (1+h) a) :
    (Fin (2+3*h+1)→ChargedQPLabel (1+h) a)→ℂ :=
  chargedQPWedgeTensor (chargedQPOccupiedMatrix
    (chargedQPGroupOccupiedLabels 2 1 1 chargedQPTrimerBaseEquiv h a (chargedB02HighTuple S)))

noncomputable def chargedB02QPMixedTensors (k h a : ℕ) (S : chargedB02HighIndex (0+h) a) :
    (Fin (2*k+1+3*h+1)→ChargedQPLabel (k+1+h) a)→ℂ :=
  chargedQPWedgeTensor (chargedQPOccupiedMatrix
    (chargedQPGroupOccupiedLabels (2*k+1) (k+1) 0 (chargedQPPairBaseEquiv k) h a
      (chargedB02HighTuple S)))

/-- All occupied Slaters use one common bounded spinor realization.
The left inverse is the explicit collision grid, rescaled by the
product of the physical one-electron projection denominators. -/
def chargedB02QPSphereStatement (n d : ℕ) {b c q : ℕ}
    (T : chargedB02HighIndex b (n+3-d)→(Fin (q+1)→ChargedQPLabel c (n+3-d))→ℂ)
    (D : MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b (n+3-d)→ℂ)) : Prop :=
  let m := n-2-d
  let flux := 2*(2*n-1)+m
  q+1=2*n ∧ c=m+2 ∧ b=2*d ∧
  ∃ U V W : ChargedQPLabel c (n+3-d)→ℂ[X],
    (∀ j,chargedCoeffBound (m+3) (U j) ∧ chargedCoeffBound (m+3) (V j) ∧
      chargedCoeffBound (m+3) (W j)) ∧
    Function.LeftInverse ((chargedQPQuadraticDen flux)^(2*n) • D)
      (chargedB02QPTensorMap flux T U V W) ∧
    Module.finrank ℂ (LinearMap.range (chargedB02QPTensorMap flux T U V W))=
      Nat.choose (n+3-d) (2*d)

theorem chargedB02QPSphere_of_grid (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    {b c r h : ℕ} (hc : c=(n-2-d)+2) (hb : b=2*d) (hq : r+3*h+1=2*n)
    (T : chargedB02HighIndex b (n+3-d)→(Fin (r+3*h+1)→ChargedQPLabel c (n+3-d))→ℂ)
    (D : MvPolynomial (Fin (r+3*h+1)) ℂ→ₗ[ℂ](chargedB02HighIndex b (n+3-d)→ℂ))
    (hD : ∀ Ahi Bhi : Fin (n+3-d)→ℂ[X],∀ f : chargedB02HighIndex b (n+3-d)→ℂ,
      D (∑ S,MvPolynomial.C (f S)*
        chargedQPProjectOnList (chargedQPLabelA c (n+3-d) (chargedQPOriginalP n) Ahi)
          (chargedQPLabelB c (n+3-d) Bhi) (chargedQPLabelC c (n+3-d)) (T S)
          (chargedQPTrimerList r h) (chargedVandermonde^2))=f) :
    chargedB02QPSphereStatement n d T D := by
  obtain ⟨F0,F1,F2,hF⟩ := chargedQPPhysicalHighBasis_exists n d hd hn
  have hi : 2*n-1=r+3*h := by omega
  unfold chargedQPOriginalP at hD
  rw [hi] at hD
  obtain ⟨U,V,W,hUV,hleft,hdim⟩ := chargedB02QPSphere_recover
    (r:=r) (h:=h) hc F0 F1 F2
    (fun i=>⟨(hF i).1,(hF i).2.1,(hF i).2.2.1⟩) (fun i=>(hF i).2.2.2) T D hD
  refine ⟨hq,hc,hb,U,V,W,hUV,?_,?_⟩
  · simpa only [hi,hq] using hleft
  · change Module.finrank ℂ (LinearMap.range
      (chargedB02QPTensorMap (2*(2*n-1)+(n-2-d)) T U V W))=Nat.choose (n+3-d) (2*d)
    rw [hi,hdim,hb]

/-- B.11 at p=2, in the sphere product basis, including n=3d. -/
theorem chargedB02_QP_sphere (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    let P := chargedQPOriginalP n
    (n=3*d → chargedB02QPSphereStatement n d
      (chargedB02QPAllTensors (2*d-1) (n+3-d))
      (chargedB02QPAllDecoder (2*d-1) (n+3-d) P)) ∧
    (3*d<n → chargedB02QPSphereStatement n d
      (chargedB02QPMixedTensors (n-3*d-1) (2*d) (n+3-d))
      (chargedB02QPMixedDecoder (n-3*d-1) (2*d) (n+3-d) P)) := by
  constructor
  · intro he
    apply chargedB02QPSphere_of_grid n d hd hn (r:=2) (h:=2*d-1) (by omega) (by omega) (by omega)
    intro Ahi Bhi f
    exact (chargedB02_QP_recovery n d hd hn Ahi Bhi).1 he f
  · intro he
    apply chargedB02QPSphere_of_grid n d hd hn (r:=2*(n-3*d-1)+1) (h:=2*d)
      (by omega) (by omega) (by omega)
    intro Ahi Bhi f
    exact (chargedB02_QP_recovery n d hd hn Ahi Bhi).2 he f

end FQHEResearch
