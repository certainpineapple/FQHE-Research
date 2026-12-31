import FQHEResearch.StaticD05Sector

/-! D05 positive packet: exact signed reduction on the actual five-particle
D.14 form for p=1,2. We use all same-size subset averages instead of
requiring a separate permutation covariance of each integral infimum. -/

namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane
noncomputable section

def fiveBucket (j : ℕ) : Finset (Labels 5) :=
  (subsets 5).filter fun I => I.card = j

theorem five_bucket_cards :
    (fiveBucket 3).card = 10 ∧ (fiveBucket 4).card = 5 ∧
    fiveBucket 5 = {Finset.univ} := by decide +kernel

def fiveElimSum (p M : ℕ) (x : P 5) (j : ℕ) : ℝ :=
  ∑ I ∈ fiveBucket j, eliminated p M x I

def fiveElimAverage (p M : ℕ) (x : P 5) (j : ℕ) : ℝ :=
  fiveElimSum p M x j / (fiveBucket j).card

theorem five_pair_zero {p M : ℕ} {x : P 5} (hp : p = 1 ∨ p = 2)
    (hx : Relative 5 M x) (hs : Physical p x)
    {I : Labels 5} (hI : I.card = 2) : eliminated p M x I = 0 := by
  have h : ∀ J : Labels 5, J.card = 2 →
      ∃ i j : Fin 5, i < j ∧ J = {i,j} := by decide +kernel
  obtain ⟨i,j,hi,rfl⟩ := h I hI
  rw [eliminated_pair p M x hi]
  have hz := pair_zero (l:=p-1) hi.ne hx (small_factor hp hs hi.ne)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hz
  exact hz

theorem five_full_average (p M : ℕ) (x : P 5) :
    fiveElimAverage p M x 5 = eliminated p M x Finset.univ := by
  rw [fiveElimAverage,fiveElimSum,five_bucket_cards.2.2]
  simp

theorem connected_five_averages {p M : ℕ} {x : P 5}
    (hp : p = 1 ∨ p = 2) (hx : Relative 5 M x) (hs : Physical p x) :
    connected p M x = fiveElimAverage p M x 5 -
      5 * fiveElimAverage p M x 4 + 10 * fiveElimAverage p M x 3 := by
  have h (I : Labels 5) (hI : I ∈ subsets 5) :
      (sign I : ℝ) * eliminated p M x I =
        (if I.card = 5 then eliminated p M x I else 0) -
        (if I.card = 4 then eliminated p M x I else 0) +
        (if I.card = 3 then eliminated p M x I else 0) := by
    have h₂ : 2 ≤ I.card := (Finset.mem_filter.mp hI).2
    have h₅ : I.card ≤ 5 := by simpa using Finset.card_le_univ I
    rcases (show I.card = 2 ∨ I.card = 3 ∨ I.card = 4 ∨ I.card = 5 by omega)
      with h₂ | h₃ | h₄ | h₅
    · rw [five_pair_zero hp hx hs h₂]
      simp [h₂]
    · norm_num [sign,h₃]
    · norm_num [sign,h₄]
    · norm_num [sign,h₅]
  calc
    connected p M x = ∑ I ∈ subsets 5,
        ((if I.card = 5 then eliminated p M x I else 0) -
         (if I.card = 4 then eliminated p M x I else 0) +
         (if I.card = 3 then eliminated p M x I else 0)) := by
      exact Finset.sum_congr rfl h
    _ = fiveElimSum p M x 5 - fiveElimSum p M x 4 + fiveElimSum p M x 3 := by
      simp only [fiveElimSum,fiveBucket,Finset.sum_filter,
        Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = fiveElimAverage p M x 5 -
        5 * fiveElimAverage p M x 4 + 10 * fiveElimAverage p M x 3 := by
      unfold fiveElimAverage
      rw [five_bucket_cards.1,five_bucket_cards.2.1,five_bucket_cards.2.2]
      simp only [Finset.card_singleton,Nat.cast_one,div_one,Nat.cast_ofNat]
      ring

/-- Only the three bounds with the signs required by D.14 are needed.
These are bounds on the actual subset averages, not artificial model values. -/
theorem connected_five_signed_lower {p M : ℕ} {x : P 5}
    (hp : p = 1 ∨ p = 2) (hx : Relative 5 M x) (hs : Physical p x)
    {eA eAB ε₃ ε₄ ε₅ : ℝ}
    (h₅ : eAB-ε₅ ≤ fiveElimAverage p M x 5)
    (h₄ : fiveElimAverage p M x 4 ≤ (2/5)*eA+ε₄)
    (h₃ : (1/10)*eA-ε₃ ≤ fiveElimAverage p M x 3) :
    eAB-eA-ε₅-5*ε₄-10*ε₃ ≤ connected p M x := by
  rw [connected_five_averages hp hx hs]
  linarith only [h₅,h₄,h₃]

end
end FQHEResearch.StaticD05.Sector
