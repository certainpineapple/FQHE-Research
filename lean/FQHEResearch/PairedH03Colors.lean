import FQHEResearch.PairedH03Average

/-! Exact criterion for a nonzero summand after pair specialization. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

variable {N a c k s : ℕ}

def leftFn (e : Coloring N a c) (f : Fin (N+1) → PairVar k s) (i : Fin a) :=
  f (e.symm (.inl i))

def rightFn (e : Coloring N a c) (f : Fin (N+1) → PairVar k s) (i : Fin c) :=
  f (e.symm (.inr i))

theorem core_ne_iff (e : Coloring N a c) (f : Fin (N+1) → PairVar k s) :
    rename f (core e) ≠ 0 ↔ Function.Injective (leftFn e f) ∧ Function.Injective (rightFn e f) := by
  letI : NoZeroDivisors (Poly (PairVar k s)) := JainA02GroupingShiftBridge.rpoly_noZeroDivisors k s
  rw [core,map_mul,map_pow,mul_ne_zero_iff,pow_ne_zero_iff (by decide : 3 ≠ 0),
    square_nonzero,square_nonzero]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨fun i j h₁ => Sum.inl.inj (e.symm.injective (h (left_mem e i) (left_mem e j) h₁)),
      fun i j h₂ => Sum.inr.inj (e.symm.injective (h' (right_mem e i) (right_mem e j) h₂))⟩
  · rintro ⟨h,h'⟩
    constructor
    · intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [h (show leftFn e f i = leftFn e f j from hxy)]
    · have hh (x) (hx : x ∈ (LeftGroup e)ᶜ) : ∃ j, e.symm (.inr j) = x := by
        obtain ⟨i|j,rfl⟩ := e.symm.surjective x
        · exact False.elim (mem_compl.mp hx (left_mem e i))
        · exact ⟨j,rfl⟩
      intro x hx y hy hxy
      obtain ⟨i,rfl⟩ := hh _ hx
      obtain ⟨j,rfl⟩ := hh _ hy
      rw [h' (show rightFn e f i = rightFn e f j from hxy)]

theorem average_zero {b c' : ℕ} (e : Coloring N b c') (E : Fin c' ≃ PairVar b s)
    (h : a < b) (q : Poly (PairVar a c)) :
    rename (join E ∘ e) (average N q) = 0 := by
  rw [average,map_sum]
  apply sum_eq_zero
  intro u _
  rw [seed,map_mul]
  suffices rename (join E ∘ e) (core u) = 0 by rw [this,zero_mul]
  by_contra hn
  have h₁ := Fintype.card_le_of_injective _ ((core_ne_iff _ _).mp hn).2
  have h₂ := Fintype.card_congr e
  have h₃ := Fintype.card_congr u
  have h₄ := Fintype.card_congr E
  simp [PairVar] at *
  omega

theorem unique_single {e : Coloring N a c} {E : Fin c ≃ PairVar a s}
    {x y : Fin (N+1)} {j : Fin s} (hx : join E (e x) = .inr j) (hy : join E (e y) = .inr j) :
    x = y := by
  apply e.injective
  generalize e x = u at *
  generalize e y = v at *
  cases u <;> cases v <;> simp [join] at *
  exact E.injective (hx.trans hy.symm)

end FQHEResearch.PairedH03
