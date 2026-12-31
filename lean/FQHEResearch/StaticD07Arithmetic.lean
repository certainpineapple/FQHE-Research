import FQHEResearch.StaticD07Envelope

/-! A finite rational test for (D.47). All binomials use the descending
factorial formula, so these decisions reduce in the kernel. -/

namespace FQHEResearch.StaticD07

def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => sumQ f k + f k

def etaQ (ρ : ℚ) (D n : ℕ) : ℚ :=
  sumQ (fun j => (Nat.fast_choose n j : ℚ) * Nat.fast_choose D j * ρ^(n-j)) (D+1)

def tauQ (b : ℚ) (D L n : ℕ) : ℚ :=
  sumQ (fun r => (Nat.fast_choose (n+D) D : ℚ) * (Nat.fast_choose (n+D) r : ℚ)^2 /
    Nat.fast_choose n r * b^(n-r)) (L+1)

def growthQ (n k : ℕ) : ℚ := (n+1 : ℚ) / (n+1-k)

def checkQ (ρ b A B δ : ℚ) (D L g n : ℕ) : Prop :=
  let a := ((g-1 : ℕ) : ℚ) * etaQ ρ D n
  let y := g * tauQ b D L n
  let left := δ/2 - A*(4*a+2*B*y)
  D+L < n ∧ ρ * growthQ n D < 1 ∧
    b * growthQ (n+D) D * growthQ (n+D) L ^ 2 < 1 ∧
    a ≤ 1/2 ∧ 0 < left ∧ 32*A^2*B^2*y < left^2

instance (ρ b A B δ : ℚ) (D L g n : ℕ) :
    Decidable (checkQ ρ b A B δ D L g n) := by
  unfold checkQ
  dsimp only
  infer_instance

theorem cast_sumQ (f : ℕ → ℚ) (n : ℕ) :
    (sumQ f n : ℝ) = ∑ k ∈ Finset.range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [sumQ, Rat.cast_add, ih, Finset.sum_range_succ]

theorem cast_etaQ (ρ : ℚ) (D n : ℕ) : (etaQ ρ D n : ℝ) = eta ρ D n := by
  rw [etaQ, cast_sumQ]
  simp only [eta, etaTerm, Nat.choose_eq_fast_choose, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow]

theorem cast_tauQ (b : ℚ) (D L n : ℕ) : (tauQ b D L n : ℝ) = tau b D L n := by
  rw [tauQ, cast_sumQ]
  simp only [tau, tauTerm, Nat.choose_eq_fast_choose, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_div]

theorem cast_growthQ (n k : ℕ) : (growthQ n k : ℝ) = growth n k := by
  simp [growthQ, growth]

end FQHEResearch.StaticD07
