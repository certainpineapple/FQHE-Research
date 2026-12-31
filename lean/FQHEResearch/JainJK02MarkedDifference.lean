import FQHEResearch.JainJK02Squarefree
import FQHEResearch.JainJK02MatchingEdge
import FQHEResearch.JainA05DetectorCoeff
import FQHEResearch.JainA02PhysicalDelta

open MvPolynomial
namespace FQHEResearch.JainJK02MarkedDifference
open JainJK02Squarefree JainJK02MatchingEdge
open JainA05Detector JainDifferencePrime JainA02RelativeIdeal

variable {N : ℕ}

private noncomputable def markerQuotient (N : ℕ) :
    P N →+* MarkerRing (Fin (N+1)) ℂ :=
  Ideal.Quotient.mk (squareIdeal : Ideal (P N))

noncomputable def scalar : ℂ→+*MarkerRing (Fin (N+1)) ℂ :=
  (markerQuotient N).comp (C : ℂ →+* P N)

noncomputable def markedShift (z : Fin (N+1)→ℂ) :
    P N→+*MarkerRing (Fin (N+1)) ℂ :=
  (markerQuotient N).comp ((shift z).toRingHom : P N →+* P N)

theorem markedShift_difference (z : Fin (N+1)→ℂ) (i j : Fin (N+1)) :
    markedShift z (difference i j)=scalar (N:=N) (z j-z i)+marker j-marker i := by
  change Ideal.Quotient.mk (squareIdeal : Ideal (P N)) (shift z (X j-X i))=_
  rw [map_sub,shift_X,shift_X,map_sub,map_add,map_add]
  change scalar (N:=N) (z j)+marker j-(scalar (N:=N) (z i)+marker i)=_
  rw [map_sub]
  ring

/-- Exact single Vandermonde edge at distinct points, in the
square-zero derivative-marker ring. Every physical q-fold edge
has a singleton factor for each endpoint and one pair factor. -/
theorem markedDifference_pow (z : Fin (N+1)→ℂ) (i j : Fin (N+1))
    (h : z j-z i≠0) (q : ℕ) :
    markedShift z ((difference i j)^q) =
      scalar (N:=N) (z j-z i)^q *
        (1-(q:MarkerRing (Fin (N+1)) ℂ)*marker i*scalar (N:=N) ((z j-z i)⁻¹)) *
        (1+(q:MarkerRing (Fin (N+1)) ℂ)*marker j*scalar (N:=N) ((z j-z i)⁻¹)) *
        (1+(q:MarkerRing (Fin (N+1)) ℂ)*marker i*marker j*scalar (N:=N) ((z j-z i)⁻¹)^2) := by
  let d := z j-z i
  let x : MarkerRing (Fin (N+1)) ℂ := -(marker i*scalar (N:=N) d⁻¹)
  let y : MarkerRing (Fin (N+1)) ℂ := marker j*scalar (N:=N) d⁻¹
  have hdx : scalar (N:=N) d*scalar (N:=N) d⁻¹=1 := by
    rw [← map_mul,mul_inv_cancel₀ h,map_one]
  have hx : x*x=0 := by
    dsimp [x]
    calc
      _=(marker i)^2*(scalar (N:=N) d⁻¹)^2:=by ring
      _=0:=by rw [marker_square,zero_mul]
  have hy : y*y=0 := by
    dsimp [y]
    calc
      _=(marker j)^2*(scalar (N:=N) d⁻¹)^2:=by ring
      _=0:=by rw [marker_square,zero_mul]
  have he : scalar (N:=N) d+marker j-marker i=scalar (N:=N) d*(1+x+y) := by
    dsimp [x,y]
    calc
      _=scalar (N:=N) d+marker j*(scalar (N:=N) d*scalar (N:=N) d⁻¹)-marker i*(scalar (N:=N) d*scalar (N:=N) d⁻¹) := by rw [hdx,mul_one,mul_one]
      _=_:=by ring
  rw [map_pow,markedShift_difference]
  change (scalar (N:=N) d+marker j-marker i)^q=_
  rw [he,mul_pow,powered_edge_factor x y hx hy]
  dsimp [x,y,d]
  ring

end FQHEResearch.JainJK02MarkedDifference
