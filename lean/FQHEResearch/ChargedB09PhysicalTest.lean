import FQHEResearch.ChargedB09Complete
import FQHEResearch.ChargedB09Criterion

/-! Exact contact kernel and identifying coordinates on the actual
eight-electron spherical highest-weight sectors. -/

open Module
namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal ChargedB06

theorem detect {S : Screen} (hs : Regular S)
    (h : Distinguishes (68-S.spin) S.tests S.points)
    (v : P 7) (hv : v ∈ filtered S) (hz : inspect S v = 0) : v = 0 := by
  obtain ⟨hf,hstat,hr,he⟩ := flat_iff.mp hv.1
  exact coord_zero hstat (h _ (coord_supported hf he) (derivative_coord hstat hf hr)
    (raw_zero hs hv.2) (coord_silent hs hz))

theorem zero_exact : Calibrated spinZero where
  toRegular := regular0
  dimension := (peak_size 0 (by decide)).trans (eight_multiplicities 2 (by decide)).2.2.2.2
  kills := fun _ hv => ⟨hv.1,test0 hv.2⟩
  detects := detect regular0 singlet

theorem one_exact : Calibrated spinOne where
  toRegular := regular1
  dimension := (peak_size 1 (by decide)).trans (eight_multiplicities 2 (by decide)).2.2.2.1
  kills := fun _ hv => ⟨hv.1,test1 hv.2⟩
  detects := detect regular1 vector

theorem two_exact : Calibrated spinTwo where
  toRegular := regular2
  dimension := (peak_size 2 (by decide)).trans (eight_multiplicities 2 (by decide)).2.2.1
  kills := by
    intro v hv
    obtain ⟨_,_,hr,he⟩ := flat_iff.mp hv.1
    have he' : JainA02OriginalSinglet.globalEuler v = MvPolynomial.C (66:ℂ)*v := by
      change _ = MvPolynomial.C ((66:ℕ):ℂ)*v at he
      simpa using he
    exact ⟨hv.1,test2 hv.2 hr he'⟩
  detects := detect regular2 quadrupole

theorem contact_kernels :
    physical spinZero = filtered spinZero ∧
    physical spinOne = filtered spinOne ∧
    physical spinTwo = filtered spinTwo :=
  ⟨zero_exact.kernel,one_exact.kernel,two_exact.kernel⟩

end FQHEResearch.ChargedB09.Electronic
