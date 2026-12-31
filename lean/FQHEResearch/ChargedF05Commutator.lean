import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! Mixed commutators with multiplication extract the highest
differential order. At that order only the permanent survives. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {R I : Type*} [CommRing R] {n m : ℕ}

def mix (P : ℕ → R) (L : R → R) : {m : ℕ} → (Fin m → ℕ) → R → R
  | 0, _,f => L f
  | _+1, d,f => mix P L (d ∘ Fin.succ) (P (d 0)*f) - P (d 0)*mix P L (d ∘ Fin.succ) f

theorem mix_id (P : ℕ → R) (d : Fin (m+1) → ℕ) (f : R) :
    mix P id d f = 0 := by
  induction m generalizing f with
  | zero => simp [mix]
  | succ m ih => rw [mix,ih,ih,mul_zero,sub_self]

structure First (R : Type*) [CommRing R] (I : Type*) where
  P : ℕ → R
  row : I → R → R
  coeff : I → ℕ → R
  diff : ∀ i a b, row i (a-b) = row i a - row i b
  leibniz : ∀ i a f, row i (P a * f) = P a * row i f + coeff i a * f

variable (D : First R I)

theorem mix_row (L : R → R) (i : I) (d : Fin (m+1) → ℕ) (f : R) :
    mix D.P (D.row i ∘ L) d f =
      D.row i (mix D.P L d f) +
      ∑ j, D.coeff i (d j) * mix D.P L (d ∘ j.succAbove) f := by
  induction m generalizing f with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [mix,Function.comp_apply,Fin.sum_univ_zero,D.diff,D.leibniz]
    ring
  | succ m ih =>
    conv_rhs =>
      rhs
      rw [Fin.sum_univ_succ]
    rw [show mix D.P L d f = mix D.P L (d ∘ Fin.succ) (D.P (d 0)*f) -
      D.P (d 0)*mix D.P L (d ∘ Fin.succ) f by rw [mix]]
    rw [mix,ih,ih,D.diff,D.leibniz]
    simp only [Fin.succAbove_zero,Function.comp_apply]
    have e (j : Fin (m+1)) :
        mix D.P L (d ∘ j.succ.succAbove) f =
        mix D.P L ((d ∘ Fin.succ) ∘ j.succAbove) (D.P (d 0)*f) -
        D.P (d 0) * mix D.P L ((d ∘ Fin.succ) ∘ j.succAbove) f := by
      rw [mix]
      simp only [Function.comp_def,Fin.succ_succAbove_succ,Fin.succ_succAbove_zero]
    simp only [e,mul_sub,Finset.sum_sub_distrib,mul_add,Finset.mul_sum]
    have hc (j : Fin (m+1)) : D.coeff i (d j.succ) *
        (D.P (d 0) * mix D.P L ((d ∘ Fin.succ) ∘ j.succAbove) f) =
        D.P (d 0) * (D.coeff i (d j.succ) * mix D.P L ((d ∘ Fin.succ) ∘ j.succAbove) f) :=
      mul_left_comm _ _ _
    simp only [hc]
    ring

def sequence (l : List I) : R → R :=
  l.foldr (fun i L => D.row i ∘ L) id

theorem mix_high (l : List I) (d : Fin m → ℕ) (h : l.length < m) (f : R) :
    mix D.P (sequence D l) d f = 0 := by
  induction l generalizing m with
  | nil =>
    cases m with
    | zero => simp at h
    | succ m => exact mix_id _ _ _
  | cons i l ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      have hl : l.length < m := Nat.lt_of_succ_lt_succ h
      have hz : D.row i 0 = 0 := by simpa using D.diff i 0 0
      change mix D.P (D.row i ∘ sequence D l) d f = 0
      rw [mix_row,ih d (by omega),hz]
      simp only [ih _ hl,mul_zero,Finset.sum_const_zero,add_zero]

end FQHEResearch.OrbitalWindow.Mark
