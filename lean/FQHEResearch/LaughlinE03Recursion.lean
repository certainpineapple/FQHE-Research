import FQHEResearch.LaughlinE03Lifts
import FQHEResearch.LaughlinE03Filtration

/-! Rank of the two families of lifts. A linear section is used in each
smaller quotient so a vanishing class also kills its chosen representative. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open LinearMap Module

theorem H_step (s m k t n : ℕ) (hle : fil t k ≤ fil (s+1) k)
    (hy : ∀ y ∈ fil t k, y * z (s+1) 0 ∈ I (s+1) m → y ∈ I t n) :
    H s (m-2) (k+1) + H t n k ≤ H (s+1) m (k+1) := by
  let p := Submodule.inclusion (fil_step s (k+1))
  let r : fil t k →ₗ[ℂ] fil (s+1) (k+1) :=
    ((LinearMap.mulRight ℂ (z (s+1) 0)).comp (fil t k).subtype).codRestrict _
      (fun y => fil_mul (hle y.property))
  apply two_lifts (proj s (m-2) (k+1)) (proj t n k) (proj (s+1) m (k+1)) p r
  · intro x y he
    have ht : x.val + y.val * z (s+1) 0 ∈ I (s+1) m :=
      (proj_zero (p x + r y)).mp he
    have hx := kill_mem (s := s) (m := m) (Submodule.mem_sup_left ht)
    rw [map_add, map_mul, kill_head, mul_zero, add_zero, kill_fil x.property] at hx
    exact (proj_zero x).mpr hx
  · intro y he
    exact (proj_zero y).mpr (hy _ y.property ((proj_zero (r y)).mp he))

/-- The two-branch filtration inequality (51). Here M = m+2 and k is
written as k+1. A negative relation count in the second branch becomes zero. -/
theorem H_rec (s m k : ℕ) :
    H (s+1) m (k+1) + H s (m-1) k ≤ H (s+2) (m+2) (k+1) := by
  refine H_step (s+1) (m+2) k s (m-1) ((fil_step s k).trans (fil_step (s+1) k)) ?_
  intro y hy h
  have ht := kill_A (m := m+1) ((colon (by omega : 2 ≤ m+2) y).mp h)
  rw [kill_fil (fil_step s k hy)] at ht
  have hu := kill_mem ht
  rw [kill_fil hy] at hu
  simpa [show m+1-2 = m-1 by omega] using hu

theorem H_free (s k : ℕ) :
    H s 0 (k+1) + H (s+1) 0 k ≤ H (s+1) 0 (k+1) := by
  refine H_step s 0 k (s+1) 0 le_rfl ?_
  intro y _ h
  rw [I, Submodule.mem_bot] at h ⊢
  exact (mul_eq_zero.mp h).resolve_right (z_ne _)

theorem H_square (s k : ℕ) : H s 0 (k+1) + H s 0 k ≤ H (s+1) 1 (k+1) := by
  refine H_step s 1 k s 0 (fil_step s k) ?_
  intro y hy h
  rw [I, I, bot_sup_eq, q_zero] at h
  obtain ⟨p,hp⟩ := Ideal.mem_span_singleton'.mp h
  rw [← mul_assoc] at hp
  have he := congrArg (kill s) (mul_right_cancel₀ (z_ne _) hp)
  rw [map_mul, kill_head, mul_zero, kill_fil hy] at he
  rw [I, Submodule.mem_bot]; exact he.symm

end FQHEResearch.LaughlinE03