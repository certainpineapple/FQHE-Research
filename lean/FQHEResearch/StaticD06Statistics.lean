import FQHEResearch.StaticD06Action

/-! Every physical lowest-level polynomial gives a statistics vector
by orthogonal projection, without assuming it lies in the matching bands. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

theorem star_phase (n : ℕ) : star (phase n) = phase n := by
  simp only [phase,star_pow,star_neg,star_one]

theorem phase_sq (n : ℕ) : phase n * phase n = 1 := by rw [phase_mod,sign_sq]

theorem star_factor (M : ℕ) (f : Frame) (j k : ℕ) :
    star (factor M f j k) = factor M f j k := by
  simp only [factor,turn]
  split_ifs <;> simp only [star_mul',star_phase,star_one]

theorem oriented_factor (M : ℕ) (x : Band) (f : Frame) (j k : ℕ) :
    oriented M x f j k = factor M f j k * x (moved f j k) := by
  unfold oriented moved factor
  split <;> rfl

theorem analyze_covariant {p : ℕ} {x : P 4} (hx : Physical p x) (M : ℕ) :
    Covariant p M (analyze p M x) := by
  constructor
  · intro t j k hn
    by_contra h
    exact hn (by simp [analyze,mem_slots,h])
  intro f j k
  have hr : Function.Injective (labels f) := fun i l => frame_injective f i l
  have he : labels f = labels f ∘ canonical 0 := by funext i; fin_cases i <;> rfl
  have ht := rename_pairing hr M (basis M (0,j,k)) x
  rw [change_basis hr he,physical_frame hx f,pairing_left,pairing_mul,star_factor] at ht
  rw [oriented_factor]
  by_cases h : j+k ≤ cutoff p
  · rw [analyze,if_pos ((move_slots _ _ _ _).mpr h),analyze,if_pos (mem_slots.mpr h),← ht,
      mul_left_comm (crossing p f),← mul_assoc (crossing p f),crossing,phase_sq,one_mul]
  · simp [analyze,move_slots,mem_slots,h]

theorem physical_statistics {p M : ℕ} {x : P 4} (hp : Physical p x)
    (hm : cutoff p ≤ M) :
    Statistics p (M%2) (analyze p M x) :=
  band_statistics hm (analyze_covariant hp M)

theorem swap_frame (i j : Fin 4) (t : I) :
    ∃ f, labels f = Equiv.swap i j ∘ canonical t := by
  have hb : labels (base t) = canonical t := by funext a; fin_cases a <;> rfl
  rw [← hb]
  exact frames_cover _ ((Equiv.swap i j).injective.comp (fun a b => frame_injective (base t) a b))

theorem swap_character {f : Frame} {i j : Fin 4} {t : I} (hij : i ≠ j)
    (he : labels f = Equiv.swap i j ∘ canonical t) (p : ℕ) :
    crossing p f = phase (p-1) * χ p t := by
  have hb : labels (base t) = canonical t := by funext a; fin_cases a <;> rfl
  rw [← hb] at he
  rw [step_character p hij he,crossing_eq]
  simp [base,turn]

end
end FQHEResearch.StaticD06
