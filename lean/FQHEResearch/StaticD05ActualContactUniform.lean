import FQHEResearch.StaticD05ActualRowUniform

/-! Uniform-in-degree bound on the original physical labelled
contact, with the exact low-window readout retained. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def pairContactConstant (s p : ℕ) : ℝ :=
  planeWeight p / 2 * ((Fintype.card (Pattern s):ℝ)*1372)

theorem pair_contact_constant_nonneg (s p : ℕ) : 0 ≤ pairContactConstant s p := by
  unfold pairContactConstant
  have := (planeWeight_pos p).le
  positivity

theorem actual_row_energy_bound {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (hF : ∀ b, PairLow i j 4 (F b)) (b : Pattern s) :
    actualRowEnergy p i j F b ≤ 1372*waveFischerMass F := by
  obtain ⟨h0,h1,h2,h3⟩ := actual_pair_row_norm_bounds hp hne F hF b
  have hm : 0 ≤ waveFischerMass F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs (k : Fin 4) (c : ℝ)
      (h : ‖actualPairRow p i j F b k‖ ≤ c*Real.sqrt (waveFischerMass F)) :
      ‖actualPairRow p i j F b k‖^2 ≤ c^2*waveFischerMass F := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [mul_pow,Real.sq_sqrt hm] at h'
  have h0' := hs 0 36 h0
  have h1' := hs 1 8 h1
  have h2' := hs 2 4 h2
  have h3' := hs 3 6 h3
  unfold actualRowEnergy
  split_ifs <;> nlinarith

theorem actual_contact_low_bound {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (hF : ∀ b, PairLow i j 4 (F b)) :
    contact i j p F ≤ pairContactConstant s p * waveFischerMass F := by
  rw [actual_contact_rows hp hne]
  have hm : 0 ≤ waveFischerMass F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ b : Pattern s, if b i=false ∧ b j=false then actualRowEnergy p i j F b else 0) ≤
      ∑ _ : Pattern s, 1372*waveFischerMass F := by
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · exact actual_row_energy_bound hp hne F hF b
    · positivity
  refine (mul_le_mul_of_nonneg_left hs (div_nonneg (planeWeight_pos p).le (by norm_num))).trans_eq ?_
  simp only [pairContactConstant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem actual_contact_window_bound {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) :
    contact i j p F ≤ pairContactConstant s p *
      ∑ b : Pattern s, ‖physicalPairWindow i j (p+2) (F b)‖^2 := by
  rw [physical_pair_window_contact hne p F]
  apply actual_contact_low_bound hp hne
  intro b m hm
  exact (pair_low_window i j hne (p+2) (F b) m hm).trans (by omega)

end
end FQHEResearch.StaticD05
