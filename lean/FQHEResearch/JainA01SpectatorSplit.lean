import FQHEResearch.JainA03PhysicalCusp
import FQHEResearch.JainRDInternalCoordinates
import FQHEResearch.JainElectronicSequentialSweep

open scoped BigOperators
open MvPolynomial
namespace FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixNativeRank
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainSixEndpointNative
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainA04Original
open FQHEResearch.JainPhysicalCalibration
open FQHEResearch.JainRDInternalCoordinates
open FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOriginalSixConstraint

def prefixWord {r : ℕ} (a b : Bool) (v : Fin r→Bool) : Fin (r+2)→Bool :=
  Fin.cons a (Fin.cons b v)

def outerWordEquiv (r : ℕ) : ((Fin r→Bool)×(Bool×Bool))≃(Fin (r+2)→Bool) where
  toFun z:=prefixWord z.2.1 z.2.2 z.1
  invFun s:=(fun j=>s j.succ.succ,(s 0,s (Fin.succ 0)))
  left_inv z:=by
    rcases z with ⟨z,a,b⟩
    apply Prod.ext
    · funext i; rfl
    · rfl
  right_inv s:=by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro l; rfl

/-- Exact finite prefix/spectator separation for arbitrary ordinary
coefficient function F. The same outer R/D weights multiply all
four inner Boolean choices. -/
theorem split_internal_RD (r p : ℕ) (a b : Bool) (v : Fin r→Bool)
    (F : (Fin (r+2)→Bool)→ℝ) :
    (∑ s,(∏ i,localRD p (prefixWord a b v i) (s i))*F s)=
      ∑ z : Fin r→Bool,(∏ i,localRD p (v i) (z i))*
        (localRD p a false*localRD p b false*F (prefixWord false false z)+
        localRD p a false*localRD p b true*F (prefixWord false true z)+
        localRD p a true*localRD p b false*F (prefixWord true false z)+
        localRD p a true*localRD p b true*F (prefixWord true true z)) := by
  rw [← (outerWordEquiv r).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,outerWordEquiv,Equiv.coe_fn_mk,prefixWord,Fin.prod_univ_succ,
    Fin.cons_zero,Fin.cons_succ]
  ring

def spectatorExp {r : ℕ} (p : ℕ) (z : Fin r→Bool) :
    Block (r+4) false→ℕ :=
  fun c=>physicalExponentP p (extendWord (prefixWord false false z)) c.val

/-- The first six output exponents of a physical prefix word
are precisely the ordinary Eq16 exponents, with the two
internal positions and fixed physical left endpoint. -/
theorem prefix_inside_exp {r : ℕ} (p : ℕ) (hp : 0<p)
    (a b : Bool) (z : Fin r→Bool) (c : Fin 3×Bool) :
    physicalExponentP p (extendWord (prefixWord a b z))
      (prefixEmbed (by omega : 3≤r+4) c)=eq16Six p a b c := by
  rcases c with ⟨i,d⟩
  fin_cases i <;> cases d <;> cases a <;> cases b <;>
    simp [prefixEmbed,physicalExponentP,physicalWord,active,extendWord,prefixWord,
      requestedExponent,eq16Six,bit] <;> omega

/-- Exterior exponents do not depend on the two prefix bits. -/
theorem prefix_outside_exp {r : ℕ} (p : ℕ) (a b : Bool) (z : Fin r→Bool)
    (c : Block (r+4) false) :
    physicalExponentP p (extendWord (prefixWord a b z)) c.val=spectatorExp p z c := by
  have hc : 3≤c.val.1.val := by
    have h:=c.prop
    simp [sixCols] at h
    omega
  unfold spectatorExp physicalExponentP requestedExponent physicalWord
  by_cases ha : active (r+2) c.val.1=true
  · have hact : 0<c.val.1.val∧c.val.1.val<r+3 := by simpa [active] using ha
    have he : (⟨c.val.1.val-1,by omega⟩ : Fin (r+2))=
        (⟨c.val.1.val-3,by omega⟩ : Fin r).succ.succ := by
      apply Fin.ext
      change c.val.1.val-1=c.val.1.val-3+1+1
      omega
    simp only [ha,if_true,extendWord,dif_pos hact,he,prefixWord,Fin.cons_succ]
  · have hf : active (r+2) c.val.1=false := by cases h:active (r+2) c.val.1 <;> simp_all
    simp [hf]

theorem prefix_exp_split {r : ℕ} (p : ℕ) (hp : 0<p)
    (a b : Bool) (z : Fin r→Bool) :
    physicalExponentP p (extendWord (prefixWord a b z))=
      combineOutput (by omega : 3≤r+4) (fun i=>eq16Six p a b (endpointColFrame i))
        (spectatorExp p z) := by
  funext c
  by_cases hc : sixCols c=true
  · let i:=(insideFrame (by omega : 3≤r+4)).symm ⟨c,hc⟩
    have hi : (insideFrame (by omega : 3≤r+4) i).val=c :=
      congrArg Subtype.val ((insideFrame (by omega : 3≤r+4)).apply_symm_apply ⟨c,hc⟩)
    have he : (insideFrame (by omega : 3≤r+4) i).val=
        prefixEmbed (by omega : 3≤r+4) (endpointColFrame i):=rfl
    conv_lhs => rw [← hi,he]
    rw [prefix_inside_exp p hp]
    simp only [combineOutput,hc,dif_pos]
    rfl
  · have hf : sixCols c=false := by cases h:sixCols c <;> simp_all
    have he:=prefix_outside_exp p a b z (⟨c,hf⟩ : Block (r+4) false)
    simpa [combineOutput,hc] using he

/-- Real physical R/D word split into actual Eq16 measurements
with explicit exterior coefficients; not an abstract surrogate. -/
theorem actual_prefix_RD (r p : ℕ) (hp : 0<p) (P : Poly (r+4))
    (a b : Bool) (v : Fin r→Bool) :
    actualRDCoeff (r+2) p P (extendWord (prefixWord a b v)) =
      ∑ z : Fin r→Bool,(∏ i,localRD p (v i) (z i))*
        (localRD p a false*localRD p b false*aij (by omega) p P (spectatorExp p z) false false+
         localRD p a false*localRD p b true*aij (by omega) p P (spectatorExp p z) false true+
         localRD p a true*localRD p b false*aij (by omega) p P (spectatorExp p z) true false+
         localRD p a true*localRD p b true*aij (by omega) p P (spectatorExp p z) true true) := by
  unfold actualRDCoeff
  rw [rdTransform_internal,split_internal_RD]
  apply Finset.sum_congr rfl
  intro z _
  simp only [prefix_exp_split p hp,aij]

end FQHEResearch.JainA01SpectatorSplit
