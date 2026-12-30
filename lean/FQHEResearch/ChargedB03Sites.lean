import FQHEResearch.ChargedB03TestLine
import FQHEResearch.ChargedB03Exchange

/-! Two ways to place the selected singletons. The four sites
coincide at zero displacement, with all other labels still free. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14

variable {k s : ℕ}
abbrev Site (k s : ℕ) := Fin k ⊕ Fin s

namespace Sites

variable (q : Sites k s)

def mark (l : Fin k) : Site k s → Site k s
  | .inl m => .inl m
  | .inr r => if r = q.t then .inl q.i else if r = q.u then .inl l else .inr r

def pin : Site k s → Site k s :=
  collapseAny (.inl q.i) (.inl q.j) ∘ q.mark q.i

theorem pin_center (l : Fin k) :
    q.pin (.inl l) = .inl (if l = q.j then q.i else l) := by
  by_cases h : l = q.j <;> simp [pin,mark,collapseAny,h]

theorem pin_single (r : Fin s) :
    q.pin (.inr r) = if r = q.t ∨ r = q.u then .inl q.i else .inr r := by
  by_cases ht : r = q.t <;> by_cases hu : r = q.u <;>
    simp [pin,mark,collapseAny,q.ij,ht,hu,q.tu,q.tu.symm]

theorem pin_joined (z : Point k s) : q.joined (z ∘ q.pin) := by
  simp [joined,pin_center,pin_single,q.ij]

theorem join_mark (z : Point k s) (hz : z (.inl q.i) = z (.inl q.j)) :
    z ∘ q.mark q.i = z ∘ q.mark q.j := by
  funext r
  cases r with
  | inl _ => rfl
  | inr r => simp only [Function.comp_apply,mark]; split_ifs <;> simp [hz]

theorem mark_joined (z : Point k s) (hz : z (.inl q.i) = z (.inl q.j)) :
    q.joined (z ∘ q.mark q.i) := by simp [joined,mark,hz,q.tu.symm]

theorem mark_velocity (l : Fin k) :
    moving (.inl q.j) ∘ q.mark l = q.velocity 0 1 0 (if l = q.j then 1 else 0) := by
  funext r
  cases r with
  | inl m =>
    by_cases h : m = q.i <;> simp [velocity,mark,moving,h,q.ij]
  | inr r =>
    by_cases ht : r = q.t <;> by_cases hu : r = q.u <;>
      simp [velocity,mark,moving,ht,hu,q.ij,q.tu.symm]

noncomputable def compare (γ : ℝ) (T : RPoly k s) :=
  rename (q.mark q.i) T + C (γ : ℂ) * rename (q.mark q.j) T

theorem place_compare (γ : ℝ) (T : RPoly k s) {a : Fin s → Fin k}
    (ht : a q.t = q.i) (hu : a q.u = q.i) :
    place a (q.compare γ T) =
      place a T + C (γ:ℂ) * place (Function.update a q.u q.j) T := by
  have he (l) : Sum.elim id a ∘ q.mark l = Sum.elim id (Function.update a q.u l) := by
    funext r
    cases r with
    | inl _ => rfl
    | inr r =>
      by_cases h : r = q.t
      · simp [h,mark,ht,q.tu]
      by_cases h' : r = q.u
      · simp [h',mark,q.tu.symm]
      simp [mark,h,h']
  have hm : Function.update a q.u q.i = a := by rw [← hu,Function.update_eq_self]
  simp only [place,compare,map_add,map_mul,rename_C,rename_rename,he,hm]

end Sites
end FQHEResearch.SingleHole
