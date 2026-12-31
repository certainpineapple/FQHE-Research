import FQHEResearch.JainJK01ColumnRebase
import FQHEResearch.JainJK01Samples
import FQHEResearch.JainJK01Limit
import FQHEResearch.JainJK01PairWeight

open scoped BigOperators Topology
open Filter
namespace FQHEResearch.JainJK01Original
open MvPolynomial
open JainA02RelativeIdeal JainA02OriginalEq13 JainA02PhysicalHilbert JainA02FluxBasis
open JainJK02Original JainJK02Curve JainActualPartial JainJK02MatchingRegular
open JainJK02MatchingInterpolation JainJK02MatchingDeterminant JainJK02LiteralColumns
open JainJK01ColumnRebase JainJK01ColumnProduct JainJK01Limit JainJK01PairWeight
open JainCuspNormal

/-- Exact physical JK literal column determinant with p=2r: the
empty-matching endpoint equals the actual columnwise projection
with the manuscript sign and (C_r/r)^(n+1) scale. -/
theorem literal_JK_endpoint (k r : ℕ) (hr : 0<r) :
    (physicalCurve k (2*r) (by omega) 3).val=
      (((-1:ℂ)^(r*((2*(k+3)).choose 2)))*
        ((fluxM (k+2) r+2)/(r:ℂ))^(k+4)) • physicalJKColumns (k+2) r := by
  have hp : 0<2*r := by omega
  apply distinct_eval_ext
  intro z hz
  have hM := curve_matching k (2*r) hp (3:ℂ) z hz
  rw [sub_self] at hM
  have hJ := normalized_jk_det_eval (t:=k+2) z hz r hr
  have hP := normalized_jk_physical_columns z r hr
  rw [hP] at hJ
  have hN : 2*(k+2)+2=2*(k+3) := by omega
  -- Every factor is at the identical labelled particle count.
  have hs : (-1:ℂ)^(r*((2*(k+2)+2).choose 2))*
      (-1:ℂ)^(r*((2*(k+2)+2).choose 2))=1 := by
    rw [← mul_pow]
    norm_num
  have hm' : MvPolynomial.eval z (physicalCurve k (2*r) hp 3).val =
      (MvPolynomial.eval z (JainA02PhysicalDelta.Delta (2*(k+2)+1)))^(2*r)*matchingSum 0 z := by
    rw [physicalCurve_val]
    exact hM
  trans (MvPolynomial.eval z (JainA02PhysicalDelta.Delta (2*(k+2)+1)))^(2*r)*matchingSum 0 z
  · exact hm'
  symm
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul]
  let a : ℂ := (-1:ℂ)^(r*((2*(k+3)).choose 2))*((fluxM (k+2) r+2)/(r:ℂ))^(k+4)
  change MvPolynomial.eval z (MvPolynomial.C a) *
    MvPolynomial.eval z (physicalJKColumns (k+2) r)=_
  have hea : MvPolynomial.eval z (MvPolynomial.C a)=a := MvPolynomial.eval_C a
  calc
    _ = a*MvPolynomial.eval z (physicalJKColumns (k+2) r) :=
      congrArg (fun x : ℂ=>x*MvPolynomial.eval z (physicalJKColumns (k+2) r)) hea
    _ = _ := by
      dsimp [a]
      have hcoef : (-1:ℂ)^(r*((2*(k+3)).choose 2)) =
          (-1:ℂ)^(r*((2*(k+2)+2).choose 2)) := by rw [hN]
      rw [hcoef]
      have hJ' : ((fluxM (k+2) r+2)/(r:ℂ))^(k+4)*
          MvPolynomial.eval z (physicalJKColumns (k+2) r)=
          (-1:ℂ)^(r*((2*(k+2)+2).choose 2))*
            (MvPolynomial.eval z (JainA02PhysicalDelta.Delta (2*(k+2)+1)))^(2*r)*matchingSum 0 z := hJ
      calc
        _ = (-1:ℂ)^(r*((2*(k+2)+2).choose 2)) *
          (((fluxM (k+2) r+2)/(r:ℂ))^(k+4)*MvPolynomial.eval z (physicalJKColumns (k+2) r)) := by ring
        _ = _ := by rw [hJ',← mul_assoc,← mul_assoc,hs,one_mul]

/-- Original fixed-N convergence of native normalized samples to
the physical JK column ray; theorem states the actual physical
norm topology, not only pointwise coordinate values. -/
theorem JK_native_limit (k r : ℕ) (hr : 0<r) :
    Tendsto (fun q : ℕ=>physicalEquiv _ _
      (physicalCurve k (2*r) (by omega) (physicalParameter q))) atTop
      (𝓝 (physicalEquiv _ _ (physicalCurve k (2*r) (by omega) 3))) :=
  native_to_curve_endpoint k (2*r) (by omega)

theorem HC_pair_weight (k r : ℕ) (hr : 0<r) :
    JainJK02AngularChannels.angularChannelProj (firstPair k) (2*r-1)
      (physicalEquiv _ _ (physicalCurve k (2*r) (by omega) 4))≠0 :=
  curve_pair_channel_nonzero k (2*r) (by omega) (by norm_num)

end FQHEResearch.JainJK01Original
