import FQHEResearch.JainK01Small
import FQHEResearch.JainK01Ends
import FQHEResearch.JainK01Middle

/-! Paper II, Appendix A2. Nonvanishing for every filled shell, at
the exact physical flux 7n-5, including the exceptional size n=3. -/

namespace FQHEResearch.JainK01Nonzero
open FQHEResearch
open JainK01Rows JainK01Tensor JainK01Alternant JainK01Expansion JainK01Projection
open JainK01Shell JainK01Witness JainK01Edge JainK01Ends JainK01Chain JainK01Middle
open JainK01Small

variable {N n M : ℕ}

theorem initial (hn : 4 ≤ n) (M a : ℕ) (ha : a+4 ≤ n) :
    Piece n M 0 (6+3*a) (-2) a := by
  induction a with
  | zero => exact first hn M
  | succ a ih =>
    rw [Nat.cast_succ]
    refine JainK01Chain.append (s:=3) (by omega) (by omega) (by omega)
      (ih (by omega)) ?_
    simpa only [Nat.cast_succ] using (middle (n:=n) (d:=a+1) M (0+(6+3*a)) (by omega))

theorem whole (hn : 4 ≤ n) (hN : N+1 = 3*n) :
    Piece n (flux n 2) 0 (N+1) (-2) ((n : ℤ)-1) := by
  have hM := three_sevenths_flux n (by omega)
  refine JainK01Chain.append (s:=6) (by omega) (by omega) (by omega)
    (initial hn _ (n-4) (by omega)) ?_
  rw [show ((n-4 : ℕ) : ℤ)+1 = (n : ℤ)-3 by omega]
  exact last hn hM (by omega)

theorem wave_large (s : Shell N n) (hn : 4 ≤ n) : wave s 2 ≠ 0 := by
  obtain ⟨l,x,hl,_,h⟩ := whole hn (shell_count s)
  have hs : (steps 0 : Fin (N+1) → ℕ) = Fin.val := by funext i; simp [steps]
  rw [hs] at h
  let f : Index N → Fin n × Fin 3 := fun i => (⟨(l i).1,hl i⟩,(l i).2)
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hr : (proj (flux n 2) ∘ l) i = (proj (flux n 2) ∘ l) j :=
      congrArg (shellRow (flux n 2)) hij
    rw [← slater_expansion,duplicate_zero _ _ hne hr] at h
    exact h rfl
  let s₀ : Shell N n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,Fintype.card_congr s⟩)
  exact wave_ne s s₀ (by omega) x h

theorem wave_nonzero (s : Shell N n) (hn : 3 ≤ n) : wave s 2 ≠ 0 := by
  rcases hn.eq_or_lt with he|hl
  · subst n
    have hN := shell_count s
    have : N = 8 := by omega
    subst N
    exact wave_three s
  exact wave_large s hl

end FQHEResearch.JainK01Nonzero
