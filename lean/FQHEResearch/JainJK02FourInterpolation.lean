import FQHEResearch.JainJK02FourSample
import FQHEResearch.JainJK02MatchingRegular

namespace FQHEResearch.JainJK02FourInterpolation
open Polynomial JainJK02FourSample JainJK02MatchingInterpolation
open JainJK02MatchingRegular JainJK02MatchingDeterminant
open JainA02OriginalEq4 JainCuspNormal JainA02FourBoundary
open JainA02PhysicalDelta JainA02RelativeIdeal

/-- Fix an actual point where the native four-electron state is
nonzero. This point is used only to identify its scalar coefficient,
not to restrict the physical coordinates. -/
theorem four_eval_witness (p : ℕ) (hp : 0<p) :
    ∃ z : Fin 4→ℂ,Function.Injective z ∧ MvPolynomial.eval z (nativeFour p)≠0 := by
  by_contra h
  apply nativeFour_ne p hp
  apply distinct_eval_ext
  intro z hz
  have he : MvPolynomial.eval z (nativeFour p)=0 := by
    by_contra hn
    exact h ⟨z,hz,hn⟩
  simpa only [map_zero] using he

/-- All parameters of the literal n=2 matching expression are
collinear with the native four-body state. Polynomial interpolation
uses every positive native q, including q>p. No degree bound on the
matching polynomial or assumption of pole cancellation is needed. -/
theorem four_matching_cross (p : ℕ) (hp : 0<p) (x : ℂ)
    (z w : Fin 4→ℂ) (hz : Function.Injective z) (hw : Function.Injective w) :
    (MvPolynomial.eval z (Delta 3))^p*matchingSum (t:=1) (x-3) z*
        MvPolynomial.eval w (nativeFour p)=
      (MvPolynomial.eval w (Delta 3))^p*matchingSum (t:=1) (x-3) w*
        MvPolynomial.eval z (nativeFour p) := by
  let A : ℂ[X] := C ((MvPolynomial.eval z (Delta 3))^p)*matchingPolynomial (t:=1) z*
    C (MvPolynomial.eval w (nativeFour p))
  let B : ℂ[X] := C ((MvPolynomial.eval w (Delta 3))^p)*matchingPolynomial (t:=1) w*
    C (MvPolynomial.eval z (nativeFour p))
  have he : A=B := by
    apply section_unique_values
    intro q
    dsimp only [A,B]
    simp only [eval_mul,eval_C,matchingPolynomial_eval]
    have hparam : physicalParameter q-3=((q+1:ℕ):ℂ)⁻¹ := by
      unfold physicalParameter
      push_cast
      ring
    rw [hparam]
    obtain ⟨c,_,hc⟩:=four_matching_sample p (q+1) hp (by omega)
    rw [hc z hz,hc w hw]
    ring
  have h:=congrArg (Polynomial.eval x) he
  simpa only [A,B,eval_mul,eval_C,matchingPolynomial_eval] using h

theorem four_matching_line (p : ℕ) (hp : 0<p) (x : ℂ) :
    ∃ c : ℂ,∀ z : Fin 4→ℂ,Function.Injective z→
      (MvPolynomial.eval z (Delta 3))^p*matchingSum (t:=1) (x-3) z=
        c*MvPolynomial.eval z (nativeFour p) := by
  obtain ⟨w,hw,hwn⟩:=four_eval_witness p hp
  let c:=((MvPolynomial.eval w (Delta 3))^p*matchingSum (t:=1) (x-3) w)/
    MvPolynomial.eval w (nativeFour p)
  refine ⟨c,?_⟩
  intro z hz
  apply mul_right_cancel₀ hwn
  rw [four_matching_cross p hp x z w hz hw]
  dsimp [c]
  field_simp
  <;> ring

end FQHEResearch.JainJK02FourInterpolation
