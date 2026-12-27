import FQHEResearch.JainA05ExtensionPerm

/-! Paper I, end of §10. Every local clustering vector occurs as an
actual coefficient of an extended clustering vector. Thus the reverse
inclusion for five variables gives it for two through five variables. -/

namespace FQHEResearch.JainA05Extension
open JainA02RelativeIdeal JainA05RankStability.Exterior
open JainA05Alternant JainA05LocalRows JainA05LocalKernel JainA05LocalOrders

variable {N r p : ℕ}

noncomputable def extend (e : NewSite N r) (p : ℕ) (f : P r) : P N :=
  ((r+1).factorial : ℂ)⁻¹ • exchange N p (seed e p (height e p f) f)

theorem extend_mem (e : NewSite N r) {f : P r} (hf : f ∈ K r p) :
    extend e p f ∈ K N p :=
  Submodule.smul_mem _ _ (seed_orders e _ hf).exchange_mem

theorem extend_slice (e : NewSite N r) {f : P r} (hf : f ∈ K r p) :
    coefficient e (point (topIndex r p (height e p f))) (extend e p f) = f := by
  have hn : ((r+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [extend,map_smul,exchange_slice e hf,inv_smul_smul₀ hn]

theorem step (hp : 1 ≤ p) (h : K (r+1) p ≤ U (r+1) p) : K r p ≤ U r p := by
  let e : NewSite (r+1) r := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  intro f hf
  rw [← extend_slice e hf]
  exact coefficient_U e _ hp (h (extend_mem e hf))

theorem descend (hp : 1 ≤ p) (h : K 4 p ≤ U 4 p) :
    ∀ q, 1 ≤ q → q ≤ 4 → K q p ≤ U q p := by
  have h₃ : K 3 p ≤ U 3 p := step hp h
  have h₂ : K 2 p ≤ U 2 p := step hp h₃
  have h₁ : K 1 p ≤ U 1 p := step hp h₂
  intro q hq h4
  interval_cases q <;> assumption

theorem local_eq_of_five (hp : 1 ≤ p) (h : K 4 p ≤ U 4 p)
    (q : ℕ) (hq : 1 ≤ q) (h4 : q ≤ 4) : U q p = K q p :=
  le_antisymm (U_le_K q p hp) (descend hp h q hq h4)

end FQHEResearch.JainA05Extension
