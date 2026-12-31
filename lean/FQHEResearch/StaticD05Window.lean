import FQHEResearch.StaticD05Synthesis

/-! High separation occupancy in a complete four-body block (D.28).
The bound B is increased by the cyclotron occupation in each pattern. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable {M B : ℕ} {F G : Wave 4} {x : P 4} {t : Fin 7}

def window (M B : ℕ) (t : Fin 7) : Wave 4 →ₗ[ℂ] Wave 4 :=
  LinearMap.pi fun s => (slice t (M + bars s) (B + bars s)).comp (LinearMap.proj s)

theorem window_apply (t : Fin 7) (s : Pattern 4) (F : Wave 4) :
    window M B t F s = slice t (M + bars s) (B + bars s) (F s) := rfl

theorem bars_bound (s : Pattern 4) : bars s ≤ 4 := by
  calc
    _ ≤ ∑ _ : Fin 4, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
    _ = _ := by simp

theorem lifts_diff (h : F ∈ Lifts M x) (g : G ∈ Lifts M x) : F-G ∈ Lifts M 0 :=
  ⟨by simp [h.1,g.1],fun s => (h.2 s).sub (g.2 s)⟩

theorem lifts_add (h : F ∈ Lifts M x) (g : G ∈ Lifts M 0) : F+G ∈ Lifts M x :=
  ⟨by simp [h.1,g.1],fun s => (h.2 s).add (g.2 s)⟩

theorem window_lifts (t : Fin 7) (B : ℕ) (h : F ∈ Lifts M 0) :
    window M B t F ∈ Lifts M 0 :=
  ⟨by rw [window_apply,h.1,map_zero],fun s => (slice_relative _ _ (h.2 s)).1⟩

theorem window_twice (t : Fin 7) (B : ℕ) (h : F ∈ Lifts M x) :
    window M B t (window M B t F) = window M B t F :=
  funext fun s => slice_twice t _ (h.2 s)

theorem window_deep (h : F ∈ Lifts M x) (g : G ∈ Lifts M x)
    (he : window M B t F = window M B t G) (s : Pattern 4) :
    Deep t (B+1) (F s-G s) := by
  have hz : slice t (M + bars s) (B + bars s) (F s-G s) = 0 := by
    rw [map_sub,sub_eq_zero]; exact congrFun he s
  have hd := (slice_relative t (B + bars s) ((h.2 s).sub (g.2 s))).2
  rw [hz,sub_zero] at hd
  exact hd.lower (by omega)

abbrev Incident (e : Fin 6) := {t : Fin 7 // Inside t e}

def loss (M B : ℕ) : ℝ := 7 * error (B+4) (M-3)

theorem loss_nonneg (M B : ℕ) : 0 ≤ loss M B :=
  mul_nonneg (by norm_num) (error_nonneg _ _)

theorem estimate_loss {d D : ℕ} (e : Fin 6) (hd : M-3 ≤ d) (hD : D ≤ B+4) :
    Fintype.card (Incident e) * error D d ≤ loss M B := by
  have hc : Fintype.card (Incident e) ≤ 7 := by
    simpa using Fintype.card_subtype_le (fun t : Fin 7 => Inside t e)
  unfold loss error
  have hv : (3/4 : ℝ)^d ≤ (3/4 : ℝ)^(M-3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  gcongr <;> first | assumption | exact_mod_cast hc | norm_num

end
end FQHEResearch.StaticD05.Four
