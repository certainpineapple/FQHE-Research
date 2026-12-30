import FQHEResearch.StaticD03Schur

/-! D.8 directly for the Moore–Penrose Schur operator of D.3. -/

namespace FQHEResearch.StaticD03.Sphere
open Plane Chart Filter Topology
noncomputable section

def expectation {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ) (N : ℕ) :=
  reduction (freeSpace A B N) (contactOp A B N) (bareState A B N) /
    inputNorm A B N

variable {l : ℕ} {ι κ ι₀ κ₀ : Type} [Fintype ι] [Fintype κ] [Fintype ι₀] [Fintype κ₀]
    (A : Sector l (3*l) (vandermonde^l) ι) (B : Sector l l (delta^l) κ)
    (U : Sector l (3*(l+2)) (vandermonde^(l+2)) ι₀) (V : Sector l (l+2) (delta^(l+2)) κ₀)

def mixedSchur (N : ℕ) :=
  expectation A B N - expectation A V N - expectation U B N + expectation U V N

theorem mixed_schur_limit :
    Tendsto (mixedSchur A B U V) atTop (𝓝 (Chart.difference A B)) := by
  apply (mixed_limit A B U V).congr'
  filter_upwards [schur_value A B, schur_value A V, schur_value U B, schur_value U V]
    with N hab hav hub huv
  unfold mixed
  rw [hab,hav,hub,huv]
  rfl

def fiveBody (l : ℕ) : ℕ → ℝ :=
  if l = 1 then
    mixedSchur TK.A TK.B (north 1 3 (.inr rfl)) (south 1 3 (.inr rfl))
  else mixedSchur (north l l (.inl rfl)) (south l l (.inl rfl))
    (north l (l+2) (.inr rfl)) (south l (l+2) (.inr rfl))

theorem five_body_limit {p : ℕ} (hp : 1 ≤ p) :
    0 < deltaAt (p-1) ∧ Tendsto (fiveBody (p-1)) atTop (𝓝 (deltaAt (p-1))) := by
  refine ⟨(opposite_poles hp).1,?_⟩
  unfold fiveBody deltaAt
  split_ifs <;> exact mixed_schur_limit _ _ _ _

theorem tk_five_body_limit :
    Tendsto (fiveBody (2-1)) atTop (𝓝 (54130344250743 / 935358180945625)) := by
  rw [← tk_fraction]
  exact (five_body_limit (p := 2) (by decide)).2

end
end FQHEResearch.StaticD03.Sphere