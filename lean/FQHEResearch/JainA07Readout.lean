import FQHEResearch.JainA07Differential

/-! Eq. (102) by polynomial differentiation. A contact is determined
by its value at the origin and commutation with common translation.
The statement also applies on a statistics subspace. -/

namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA02FluxOperators JainA02GlobalRaise JainA06

variable {k M : ℕ} {q : Direction k M} {A : P k → Polynomial ℂ} {V : Submodule ℂ (H k M)}

structure Readout (q : Direction k M) (A : P k → Polynomial ℂ)
    (V : Submodule ℂ (H k M)) : Prop where
  stable : ∀ f ∈ V, transport (raiseFlux Finset.univ) f ∈ V
  origin : ∀ f ∈ V, (A (polynomial f).val).coeff 0 = @inner ℂ _ _ q.v f
  move : ∀ F, Polynomial.derivative (A F) = A (globalRaise F)

theorem differential_readout (q : Direction k M) : Readout q (differential q) ⊤ :=
  ⟨fun _ _ => Submodule.mem_top, fun f _ => differential_zero q f, differential_derivative q⟩

theorem Readout.coefficient (h : Readout q A V) {f : H k M} (hf : f ∈ V) (s : ℕ) :
    (s.factorial:ℂ) * (A (polynomial f).val).coeff s =
      @inner ℂ _ _ (descendant q s) f := by
  induction s generalizing f with
  | zero =>
    rw [Nat.factorial_zero,Nat.cast_one,one_mul,h.origin f hf]
    rfl
  | succ s ih =>
    have he := ih (h.stable f hf)
    rw [polynomial_raise,← h.move,Polynomial.coeff_derivative,transport_raise_adjoint] at he
    change _ = @inner ℂ _ _ (transport (lowerFlux Finset.univ) (descendant q s)) f
    rw [← he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem Readout.coeff (h : Readout q A V) {f : H k M} (hf : f ∈ V) (s : ℕ) :
    (A (polynomial f).val).coeff s = read q f s := by
  rw [read_descendant,← h.coefficient hf,inv_mul_cancel_left₀
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

theorem Readout.degree (h : Readout q A V) {f : H k M} (hf : f ∈ V) :
    (A (polynomial f).val).natDegree ≤ spin2 q := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro s hs
  rw [h.coeff hf,read_descendant,descendant_zero q hs,inner_zero_left,mul_zero]

theorem Readout.eval (h : Readout q A V) {f : H k M} (hf : f ∈ V) (w : ℂ) :
    (A (polynomial f).val).eval w = taylorPairing q f w := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (h.degree hf)),taylorPairing]
  apply Finset.sum_congr rfl
  intro s _
  rw [h.coeff hf,mul_comm]

theorem Readout.affine (h : Readout q A V) {f : H k M} (hf : f ∈ V)
    {x : ℝ} (hx : x < 1) (t : ℝ) :
    coherent q f x t =
      (Real.sqrt (1-x):ℂ)^spin2 q * (A (polynomial f).val).eval (coord x t) := by
  rw [coherent_affine q f hx,h.eval hf]

end FQHEResearch.JainA07