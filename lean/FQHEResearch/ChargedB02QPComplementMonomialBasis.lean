import FQHEResearch.ChargedB02QPHighestComplement
import FQHEResearch.ChargedB02QPPhysicalPenaltyIntersection

namespace FQHEResearch
open Polynomial

/-- Actual finite coefficient coordinates for the highest-C target. -/
noncomputable def chargedQPBoundedCoordinateLinear (d : ℕ) (hd : 0<d) :
    (Fin d→ℂ)→ₗ[ℂ]chargedQPBoundedPolynomial d where
  toFun x := ⟨chargedCoefficientPolynomial x,chargedCoefficientPolynomial_bound hd x⟩
  map_add' x y := Subtype.ext (chargedCoefficientPolynomial_add x y)
  map_smul' c x := by
    apply Subtype.ext
    change chargedCoefficientPolynomial (c • x)=c • chargedCoefficientPolynomial x
    rw [chargedCoefficientPolynomial_smul,Algebra.smul_def,Polynomial.algebraMap_eq]

theorem chargedQPBoundedCoordinateLinear_bijective (d : ℕ) (hd : 0<d) :
    Function.Bijective (chargedQPBoundedCoordinateLinear d hd) := by
  constructor
  · intro x y h
    funext i
    have he := congrArg (fun P : chargedQPBoundedPolynomial d=>P.val.coeff i.val) h
    change (chargedCoefficientPolynomial x).coeff i.val=(chargedCoefficientPolynomial y).coeff i.val at he
    simpa only [chargedCoefficientPolynomial_coeff] using he
  · intro P
    refine ⟨fun i=>P.val.coeff i.val,Subtype.ext ?_⟩
    exact chargedCoefficientPolynomial_reconstruct_bound hd P.val P.property

noncomputable def chargedQPBoundedCoordinateEquiv (d : ℕ) (hd : 0<d) :
    (Fin d→ℂ)≃ₗ[ℂ]chargedQPBoundedPolynomial d :=
  LinearEquiv.ofBijective (chargedQPBoundedCoordinateLinear d hd)
    (chargedQPBoundedCoordinateLinear_bijective d hd)

theorem chargedQPCoefficientPolynomial_unit {d : ℕ} (i : Fin d) :
    chargedCoefficientPolynomial (chargedCoordinateUnit i)=X^i.val := by
  classical
  unfold chargedCoefficientPolynomial chargedCoordinateUnit
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp [hne]
  · simp

/-- Canonical highest-C monomial coordinate basis on ANY actual
linear complement to the lower two-shell norm kernel. -/
noncomputable def chargedQPComplementCoordinateEquiv (k : ℕ) (hk : 1≤k)
    (S : Submodule ℂ (chargedQPThreeComponents k))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear k)=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear k)=⊤) :
    (Fin (k+3)→ℂ)≃ₗ[ℂ]S :=
  (chargedQPBoundedCoordinateEquiv (k+3) (by omega)).trans
    (chargedQPHighestComplement_equiv k hk S hi hs).symm

theorem chargedQPComplementCoordinate_highest (k : ℕ) (hk : 1≤k)
    (S : Submodule ℂ (chargedQPThreeComponents k))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear k)=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear k)=⊤)
    (i : Fin (k+3)) :
    chargedQPHighestLinear k (chargedQPComplementCoordinateEquiv k hk S hi hs
      (chargedCoordinateUnit i)).val=
        chargedQPBoundedCoordinateEquiv (k+3) (by omega) (chargedCoordinateUnit i) := by
  exact (chargedQPHighestComplement_equiv k hk S hi hs).apply_symm_apply _

/-- The physical third-shell basis with highest C monomials in any
chosen complementary shell. No arbitrary high-row solution is
substituted for the actual shell; its rows are selected in S. -/
noncomputable def chargedQPOriginalComplementRow (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (S : Submodule ℂ (chargedQPThreeComponents ((n-2-d)+2)))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊤)
    (i : Fin (n+3-d)) : S :=
  chargedQPComplementCoordinateEquiv ((n-2-d)+2) (by omega) S hi hs
    (chargedCoordinateUnit (Fin.cast (by omega : n+3-d=((n-2-d)+2)+3) i))

theorem chargedQPOriginalComplementRow_highest (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (S : Submodule ℂ (chargedQPThreeComponents ((n-2-d)+2)))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊤)
    (i : Fin (n+3-d)) :
    let row := (chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val
    chargedB02HighestC row.1 row.2.1 row.2.2=X^i.val := by
  dsimp only
  have h := chargedQPComplementCoordinate_highest ((n-2-d)+2) (by omega) S hi hs
    (Fin.cast (by omega : n+3-d=((n-2-d)+2)+3) i)
  have he := congrArg (fun p : chargedQPBoundedPolynomial (((n-2-d)+2)+3)=>p.val) h
  change chargedB02HighestC
      (chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.1
      (chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.2.1
      (chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.2.2 =
    chargedCoefficientPolynomial (chargedCoordinateUnit (Fin.cast (by omega : n+3-d=((n-2-d)+2)+3) i)) at he
  rw [he,chargedQPCoefficientPolynomial_unit] <;> rfl

/-- Original physical −d injection for the third shell selected as ANY
complement to the true lower norm kernel, with actual highest-C
monomial coordinate basis inside that same shell. Both branches and
exact binomial dimensions are inherited from the full physical
readout theorem, not assumed on S. -/
theorem chargedB02_QP_original_complement (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n)
    (S : Submodule ℂ (chargedQPThreeComponents ((n-2-d)+2)))
    (hi : S⊓LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊥)
    (hs : S⊔LinearMap.ker (chargedQPHighestLinear ((n-2-d)+2))=⊤) :
    let row := fun i=> (chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val
    let Ahi := chargedQPOriginalHighA n d (fun i=>(row i).1) (fun i=>(row i).2.1) (fun i=>(row i).2.2)
    let Bhi := chargedQPOriginalHighB n d (fun i=>(row i).1) (fun i=>(row i).2.1) (fun i=>(row i).2.2)
    let P := chargedQPOriginalP n
    (n=3*d →
      Function.Injective (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPAllTrimerProjectionLinear (2*d-1) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) ∧
    (3*d<n →
      Function.Injective (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi) ∧
      Module.finrank ℂ (LinearMap.range
        (chargedQPTrimerPairProjectionLinear (n-3*d-1) (2*d) (n+3-d) P Ahi Bhi))=Nat.choose (n+3-d) (2*d)) := by
  dsimp only
  exact chargedB02_QP_original_physical_lifts n d hd hn
    (fun i=>(chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.1)
    (fun i=>(chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.2.1)
    (fun i=>(chargedQPOriginalComplementRow n d hd hn S hi hs i).val.val.2.2)
    (chargedQPOriginalComplementRow_highest n d hd hn S hi hs)

end FQHEResearch
