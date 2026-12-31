import FQHEResearch.PairedH03Improve
import FQHEResearch.PairedH03Cubic

/-! The additional orders of all six types of center-center gaps. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge JainA02Eq15MixedFactor JainA02CompactEq14
open JainA02Eq15Product

variable {I : Type} [DecidableEq I] [Fintype I] {k s : ℕ} {T : RPoly k s}
  {u : Fin k → I} {a : Fin s → I} {i j : Fin k}

variable {t : ℂ}

omit [DecidableEq I] in
theorem poly_domain (I : Type) [Fintype I] : NoZeroDivisors (MvPolynomial I ℂ) := by
  letI := finiteMvPolynomial_noZeroDivisors ℂ (Fintype.card I)
  let e := Fintype.equivFin I
  constructor
  intro p q h
  have he := congrArg (rename (R:=ℂ) e) h
  rw [map_mul,map_zero,mul_eq_zero] at he
  have hi := rename_injective (R:=ℂ) _ e.injective
  exact he.imp (fun h => hi (by rw [h,map_zero])) (fun h => hi (by rw [h,map_zero]))

theorem even_four {x y : I} {P : MvPolynomial I ℂ} (hij : x ≠ y) (hs : rename (Equiv.swap x y) P = P)
    (hd : (X x - X y)^3 ∣ P) : (X x - X y)^4 ∣ P := by
  letI : NoZeroDivisors (MvPolynomial I ℂ) := poly_domain _
  obtain ⟨Q,hQ⟩ := hd
  let D : MvPolynomial I ℂ := (X x - X y)*Q
  have he : P = (X x - X y)^2 * D := by rw [hQ]; unfold D; ring
  have hsD : rename (Equiv.swap y x) D = D := by
    rw [he,map_mul,map_pow,map_sub,rename_X,rename_X,Equiv.swap_apply_left,
      Equiv.swap_apply_right,show (X y-X x : MvPolynomial I ℂ)^2 = (X x-X y)^2 by ring] at hs
    rw [Equiv.swap_comm]
    exact mul_left_cancel₀ (pow_ne_zero _ (generic_diff_prime y x hij.symm).ne_zero) hs
  have hdD : (X x - X y)^2 ∣ D :=
    generic_singleton_square y x hij.symm D (by simp [D,collapseAny,hij.symm]) hsD
  rw [he,show 4 = 2+2 by decide,pow_add]
  exact mul_dvd_mul (dvd_refl _) hdD

open scoped Classical in
def penalty (t : ℂ) : ℕ := if t = critical then 0 else 1

theorem penalty_le (t : ℂ) : penalty t ≤ 1 := by unfold penalty; split <;> decide

theorem Law.full (L : Law t T) (hu : Function.Injective u) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 2) :
    (X (u i)-X (u j))^(2+2*penalty t) ∣ markValue u a T := by
  unfold penalty
  split
  · exact L.toReduced.equal_square hu hij (by omega) (by omega)
  · rename_i h
    exact even_four (hu.ne hij) (L.toReduced.swap hu (hi.trans hj.symm))
      (L.double_cubic h hu hij hi hj)

theorem Law.partial_order (L : Law t T) (hu : Function.Injective u) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 1) :
    (X (u i)-X (u j))^(2+penalty t) ∣ markValue u a T := by
  unfold penalty
  split
  · exact L.toReduced.two_one hu hij hi hj
  · exact L.cubic (by assumption) hu hij hi hj

theorem Best.double_empty (H : Best u a T) (L : Law t T) (ht : t ≠ 0) (hij : i ≠ j)
    (hi : multiplicityAt a (u i) = 2) (hj : multiplicityAt a (u j) = 0) :
    (X (u i)-X (u j))^3 ∣ markValue u a T := by
  obtain ⟨r,hr⟩ := marked (a:=a) (i:=u i) (by omega)
  have he := L.exchange_at hij hr hi.ge
  rw [H.split_zero hij hr hi hj,mul_zero,add_zero] at he
  exact cancel_constant ht he

end FQHEResearch.PairedH03
