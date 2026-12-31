import FQHEResearch.StaticD06Basis
import Mathlib.Tactic.LinearCombination

/-! Completeness of one Jacobi chart at every relative degree, including
all spectator occupations and all cyclotron patterns. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

inductive InChart (t : I) : ℕ → P 4 → Prop
  | zero (d) : InChart t d 0
  | atom (n j k) : InChart t (k+j+n) (ket t n j k)
  | scale {d f} (a : ℂ) : InChart t d f → InChart t d (C a * f)
  | add {d f g} : InChart t d f → InChart t d g → InChart t d (f+g)

variable {t : I} {d : ℕ} {f g : P 4}

theorem InChart.sub (h : InChart t d f) (k : InChart t d g) : InChart t d (f-g) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

theorem InChart.step (l : I) (h : InChart t d f) : InChart t (d+1) (coord t l * f) := by
  induction h with
  | zero d => rw [mul_zero]; exact .zero _
  | scale a h ih => rw [mul_left_comm]; exact ih.scale _
  | add _ _ h k => rw [mul_add]; exact h.add k
  | atom n j k =>
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 from (by decide : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2) l) with rfl|rfl|rfl
    · convert InChart.atom (t := t) (n+1) j k using 1
      unfold ket; ring
    · convert InChart.atom (t := t) n (j+1) k using 1
      · omega
      · unfold ket; ring
    · convert InChart.atom (t := t) n j (k+1) using 1
      · omega
      · unfold ket; ring

theorem InChart.diff (h : InChart t d f) (i j : Fin 4) :
    InChart t (d+1) ((X j-X i) * f) := by
  let x := fun a => (X (canonical t a) : P 4)
  have h₀ : InChart t (d+1) ((x 0 - x 2 + (x 1 - x 3))*f) := by
    have he := h.step 0
    rw [coord_expression] at he
    exact he
  have h₁ : InChart t (d+1) ((x 1-x 0)*f) := by
    have he := h.step 1
    rw [coord_expression] at he
    exact he
  have h₂ : InChart t (d+1) ((x 3-x 2)*f) := by
    have he := h.step 2
    rw [coord_expression] at he
    exact he
  have h₃ : InChart t (d+1) ((x 2-x 0)*f) := by
    convert ((h₁.sub h₂).sub h₀).scale (1/2) using 1
    have hhalf : (2 : P 4)*C (1/2:ℂ) = 1 := twice_half
    linear_combination -((x 2-x 0)*f) * hhalf
  have hb (a : Fin 4) : InChart t (d+1) ((x a-x 0)*f) := by
    fin_cases a
    · change InChart t (d+1) ((x 0-x 0)*f)
      rw [sub_self,zero_mul]; exact .zero _
    · exact h₁
    · exact h₃
    · convert h₂.add h₃ using 1
      change (x 3-x 0)*f = _
      ring
  have hs : ∀ t a, ∃ b, canonical t b = a := by decide
  obtain ⟨a,rfl⟩ := hs t i
  obtain ⟨b,rfl⟩ := hs t j
  convert (hb b).sub (hb a) using 1
  change (x b-x a)*f = _
  ring

theorem in_chart (t : I) (h : Relative 4 d f) : InChart t d f := by
  induction h with
  | const a => simpa [ket] using (InChart.atom (t := t) 0 0 0).scale a
  | zero => exact .zero _
  | add _ _ h k => exact h.add k
  | step i j _ h => exact h.diff i j

end
end FQHEResearch.StaticD06
