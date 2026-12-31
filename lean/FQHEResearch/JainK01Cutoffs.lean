import FQHEResearch.JainK01Step

/-! Paper II, (A.6). The bounds are stated in the fermionic
variables, before removing the one Vandermonde factor. -/

namespace FQHEResearch.JainK01Cutoffs
open FQHEResearch
open JainK01Tensor JainK01Projection JainK01Shell JainK01Parent JainK01Step
open JainK01Descent JainA02PhysicalHilbert

variable {N n M : ℕ} {x : H N M}

structure ShellSize (N n M : ℕ) : Prop where
  size : N+1 = 3*n
  flux_eq : M = 7*n-5
  large : 4 ≤ n

theorem actual_size (s : Shell N n) (hn : 4 ≤ n) : ShellSize N n (flux n 2) :=
  ⟨shell_count s,three_sevenths_flux n (by omega),hn⟩

def cutoff : ℕ → ℕ
  | 4 => 8
  | 5 => 17
  | 6 => 28
  | 7 => 41
  | 8 => 57
  | 9 => 75
  | 10 => 95
  | _ => 0

theorem downward (s : ShellSize N n M) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 8)
    (hx : B (k+1) 2 (cutoff (k+2)) x = 0) : B k 2 (cutoff (k+1)) x = 0 := by
  obtain ⟨hs,hM,hn⟩ := s
  have h : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine step (by decide) ?_ ?_ ?_ ?_ ?_ hx <;>
    norm_num [cutoff] <;> omega

theorem ten_lower (s : ShellSize N n M) (hx : B 9 2 95 x = 0)
    (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 9) : B k 2 (cutoff (k+1)) x = 0 := by
  have h₈ := downward s 8 (by decide) (by decide) hx
  have h₇ := downward s 7 (by decide) (by decide) h₈
  have h₆ := downward s 6 (by decide) (by decide) h₇
  have h₅ := downward s 5 (by decide) (by decide) h₆
  have h₄ := downward s 4 (by decide) (by decide) h₅
  have h₃ := downward s 3 (by decide) (by decide) h₄
  have h : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
  · exact h₇
  · exact h₈
  · exact hx

theorem cutoff_bound (s : ShellSize N n M) (k : ℕ) (hk : 3 ≤ k) (hu : k ≤ 9) :
    2*cutoff (k+1) ≤ (k+1)*M := by
  obtain ⟨hs,hM,hn⟩ := s
  have h : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [cutoff] <;> omega

theorem ten_iff (s : ShellSize N n M) :
    B 9 2 95 x = 0 ↔
      ∀ k, 3 ≤ k → k ≤ 9 → ∀ t ≤ cutoff (k+1), B k 2 t x = 0 :=
  ⟨fun h k hk hu => B_lower (by decide) (cutoff_bound s k hk hu) (ten_lower s h k hk hu),
    fun h => h 9 (by decide) (by decide) 95 (by decide)⟩

end FQHEResearch.JainK01Cutoffs
