import FQHEResearch.LaughlinE05Contract
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Real.Sqrt

/-! A complex state is represented by its two real coefficient functionals.
A local matrix is a finite sum of bra-ket products in the real test basis,
with arbitrary complex matrix entries. Its lift contracts spectator orbitals
in all orders, dividing by the number of choices for the first spectator. -/

namespace FQHEResearch.LaughlinE05
open Finset
open scoped ComplexConjugate
noncomputable section

abbrev Ket (a L : ℕ) := State a L × State a L
abbrev Block (a L : ℕ) := Ket a L → Ket a L → ℂ

variable {a L flux : ℕ}

def value (f : Module.Dual ℝ (State a L)) (x : Ket a L) : ℂ :=
  (f x.1 : ℂ) + Complex.I * f x.2

def Local (h : Block a L) : Prop :=
  ∃ (n : ℕ) (f g : Fin n → Module.Dual ℝ (State a L)) (c : Fin n → ℂ),
    ∀ y x, h y x = ∑ i, conj (value (f i) y) * c i * value (g i) x

def Positive (h : Block a L) : Prop := ∀ x, ∃ t : ℝ, 0 ≤ t ∧ h x x = t

def Kills (h : Block a L) (x : Ket a L) : Prop := ∀ y, h y x = 0

def InSpace (S : Submodule ℝ (State a L)) (x : Ket a L) : Prop := x.1 ∈ S ∧ x.2 ∈ S

/-- The physical annihilator indexed by the reversed orbital p.
The unweighted contract gives the labelled polynomial coefficient. -/
def remove (flux : ℕ) (p : Fin (L+1)) (x : Ket (a+1) L) : Ket a L :=
  let c := (Real.sqrt (flux.choose (L-p.val)))⁻¹
  (c • contract a L p.val x.1, c • contract a L p.val x.2)

theorem remove_mem (hf : L ≤ flux) (p : Fin (L+1)) (x : Ket (a+1) L)
    (S : Submodule ℝ (State a L)) :
    InSpace S (remove flux p x) ↔
      contract a L p.val x.1 ∈ S ∧ contract a L p.val x.2 ∈ S := by
  have h : (Real.sqrt (flux.choose (L-p.val)))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply ne_of_gt
    apply Real.sqrt_pos.mpr
    exact_mod_cast Nat.choose_pos (by omega : L-p.val ≤ flux)
  simp only [InSpace,remove,S.smul_mem_iff h]

def liftTerm (flux j : ℕ) (h : ∀ n, Block n L) : ∀ n, Block n L
  | 0 => if j = 0 then h 0 else 0
  | n+1 => fun y x =>
    if j = n+1 then h (n+1) y x
    else if j < n+1 then (((n+1-j : ℕ) : ℂ))⁻¹ *
      ∑ i : Fin (L+1), liftTerm flux j h n (remove flux i y) (remove flux i x)
    else 0

def hamiltonian (flux p : ℕ) (h : ∀ n, Block n L) (a : ℕ) : Block a L :=
  fun y x => ∑ j ∈ range (p+1), liftTerm flux j h a y x

/-- A single set of coefficients for all particle sectors, including zero. -/
def Realizes (flux p : ℕ) (W : ∀ n, Submodule ℝ (State n L)) : Prop :=
  ∃ h : ∀ n, Block n L, (∀ j ≤ p, Local (h j)) ∧
    ∀ a ≤ L+1, Positive (hamiltonian flux p h a) ∧
      ∀ x, Kills (hamiltonian flux p h a) x ↔ InSpace (W a) x

theorem lift_self (h : ∀ n, Block n L) (a flux : ℕ) :
    liftTerm flux a h a = h a := by
  cases a with
  | zero => simp [liftTerm]
  | succ a => funext y x; simp only [liftTerm,if_true]

theorem lift_above (h : ∀ n, Block n L) {j : ℕ} (hj : a < j) :
    liftTerm flux j h a = 0 := by
  cases a with
  | zero => rw [liftTerm,if_neg (by omega)]
  | succ a => funext y x; simp only [liftTerm,if_neg hj.ne',if_neg (not_lt.mpr hj.le)]; rfl

end
end FQHEResearch.LaughlinE05
