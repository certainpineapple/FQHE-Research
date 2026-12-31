import FQHEResearch.StaticD06Bessel
import FQHEResearch.StaticD06Covariance

/-! The permutation character of a physical polynomial and the
isometry of the Fischer form under particle relabelling. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

theorem rename_pairing {r : Fin 4 → Fin 4} (hr : Function.Injective r)
    (M : ℕ) (x y : P 4) :
    pairing M (rename r x) (rename r y) = pairing M x y := by
  suffices ⟪tensor M (rename r x),tensor M (rename r y)⟫_ℂ =
      ⟪tensor M x,tensor M y⟫_ℂ by rw [pairing,pairing,this]
  let e := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr)
  induction M generalizing x y with
  | zero =>
    have he (f : P 4) : tensor 0 (rename r f) = tensor 0 f := by
      ext w
      exact constantCoeff_rename r f
    rw [he,he]
  | succ n ih =>
    rw [inner_step,inner_step,← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪tensor n (pderiv (r i) (rename r x)),tensor n (pderiv (r i) (rename r y))⟫_ℂ = _
    rw [pderiv_rename hr,pderiv_rename hr,ih]

set_option maxRecDepth 2048

theorem swap_parity : ∀ (f : Frame) (i j : Fin 4), i ≠ j →
    inversions (Equiv.swap i j ∘ labels f) % 2 =
      (1 + inversions (labels f)) % 2 := by decide +kernel

theorem descent : ∀ f : Frame, (∀ i, labels f i = i) ∨
    ∃ i j : Fin 4, i ≠ j ∧
      inversions (Equiv.swap i j ∘ labels f) < inversions (labels f) := by decide +kernel

theorem step_character (p : ℕ) {f g : Frame} {i j : Fin 4} (hij : i ≠ j)
    (h : labels g = Equiv.swap i j ∘ labels f) :
    crossing p g = phase (p-1) * crossing p f := by
  rw [crossing,crossing,← phase_add,h]
  apply phase_eq.mpr
  rw [Nat.mul_mod,swap_parity f i j hij,← Nat.mul_mod,mul_add,mul_one]

theorem physical_frame {p : ℕ} {x : P 4} (hx : Physical p x) (f : Frame) :
    rename (labels f) x = C (crossing p f) * x := by
  induction f using WellFounded.induction
    (measure (fun f => inversions (labels f))).wf with
  | h f ih =>
    rcases descent f with hr | ⟨i,j,hij,hlt⟩
    · rw [show labels f = id from funext hr,crossing,
        show labels f = id from funext hr,show inversions id = 0 by decide]
      simp [phase]
    · obtain ⟨g,hg⟩ := frames_cover (Equiv.swap i j ∘ labels f)
        ((Equiv.swap i j).injective.comp (fun a b => frame_injective f a b))
      have he := ih g (show inversions (labels g) < inversions (labels f) by rw [hg]; exact hlt)
      have hs : labels f = Equiv.swap i j ∘ labels g := by
        rw [hg]
        funext a
        simp
      rw [step_character p hij hs,hs,← rename_rename,he,map_mul,rename_C,hx i j hij]
      simp only [phase,map_mul,map_pow,map_neg,map_one]
      ring

end
end FQHEResearch.StaticD06
