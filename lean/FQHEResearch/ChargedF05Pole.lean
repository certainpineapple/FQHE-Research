import FQHEResearch.ChargedB01PowerResidueOneBase
import FQHEResearch.JainA05LocalRows
import FQHEResearch.JainA05RowPermutation

/-! W.H. Use only derivative columns on the singletons. The B01
two-copy recurrence handles repeated markers at either center. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowPermutation

abbrev V (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Uni := Polynomial ℂ
abbrev pin := chargedResidueHeadSpecialize

variable {n p : ℕ}

def pureB (F : V n) (ε : Fin n → Fin 2) := if ε = 1 then F else 0

def raw (p : ℕ) (W N : Uni) : {n : ℕ} → V n → V n
  | 0, F => F
  | _+1, F => chargedPowerClearedResidueProjection p 1 (c p) W N (pureB F)

theorem pin_pureB (w : ℂ) (F : V (n+1)) :
    chargedResidueHeadB (pureB F) w = pureB (pin n w F) := by
  have h₀ (ε : Fin n → Fin 2) : Fin.cons (0 : Fin 2) ε ≠ (1 : Fin (n+1) → Fin 2) := by
    intro h
    have := congrFun h 0
    simp at this
  have h₁ (ε : Fin n → Fin 2) : Fin.cons (1 : Fin 2) ε = (1 : Fin (n+1) → Fin 2) ↔ ε = 1 := by
    constructor
    · intro h
      funext i
      simpa using congrFun h i.succ
    · rintro rfl
      funext i
      cases i using Fin.cases <;> simp
  funext ε
  by_cases he : ε = 1 <;> simp [he,chargedResidueHeadB,chargedResidueHeadF,pureB,h₀,h₁,apply_ite,pin]

def base (p n : ℕ) : V n := chargedVandermonde ^ (p+1)

def pinned (n : ℕ) (w : ℂ) : V n := ∏ i, (X i - C w)

theorem pin_base (p n : ℕ) (w : ℂ) :
    pin n w (base p (n+1)) = pinned n w ^ (p+1) * base p n := by
  rw [base,pin,map_pow,chargedResidueHeadSpecialize_delta,mul_pow]
  rfl

theorem base_ne (p n : ℕ) : base p n ≠ 0 := by
  apply pow_ne_zero
  cases n with
  | zero => simp [chargedVandermonde_nested]
  | succ n => rw [charged_eq_Delta]; exact JainA02PhysicalDelta.Delta_ne _

theorem pinned_ne (n : ℕ) (w : ℂ) : pinned n w ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  intro h
  have := congrArg (eval (fun _ => w+1)) h
  simp at this

theorem pin_raw (hp : 1 ≤ p) (w : ℂ) (W N : Uni) (F : V (n+1)) :
    pin n w (raw p ((Polynomial.X-Polynomial.C w)*W) N F) =
      C (N.eval w) * pinned n w^(p+1) *
        raw p ((Polynomial.X-Polynomial.C w)*W)
          (N+Polynomial.C ((p:ℂ)-c p)*W) (pin n w F) := by
  cases n with
  | zero =>
    rw [raw,raw,pin,chargedPowerResidueProjection_one_pole _ _ _ _ _ _ (by simp),pin_pureB]
    have h : (Fin.elim0 : Fin 0 → Fin 2) = 1 := by funext i; exact Fin.elim0 i
    simp [pureB,h,pinned,raw,pin]
  | succ n =>
    rw [raw,pin,chargedPowerResidueProjection_head_existing _ hp,pin_pureB,
      pinned,Finset.prod_pow,raw]

end FQHEResearch.OrbitalWindow.Mark
