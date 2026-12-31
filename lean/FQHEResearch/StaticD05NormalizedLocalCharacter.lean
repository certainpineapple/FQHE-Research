import FQHEResearch.StaticD05SignedWholeWaveAverage
import FQHEResearch.StaticD05FiveLocalInputSplit
import FQHEResearch.StaticD03Vandermonde

/-! Concrete normalized north trimer and south dimer inputs carry
the full signed exchange character, derived from actual Vandermonde
swap theorems. No hypothesis on the trial input is added. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 JainA08Orbit MvPolynomial
noncomputable section

variable {s : ℕ}

theorem physical_full_character {p : ℕ} {f : P s} (h : Physical p f)
    (σ : Equiv.Perm (Fin s)) : rename σ f=character p σ • f := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp [character]
  | mul_swap σ i j hne ih =>
    have hs : rename (Equiv.swap i j) f=character p (Equiv.swap i j) • f := by
      rw [h i j hne,character,Equiv.Perm.sign_swap hne,← C_mul']
      push_cast
      rw [map_pow,map_neg,map_one]
    change rename ((σ : Fin s→Fin s) ∘ Equiv.swap i j) f=_
    rw [← rename_rename,hs,map_smul,ih,smul_smul,character_mul,mul_comm]

theorem normalized_triple_physical (p : ℕ) : Physical p (normalizedTriple (p-1)) := by
  intro i j hne
  unfold normalizedTriple
  rw [map_mul,rename_C,map_pow,StaticD03.Chart.anti_vandermonde i j hne,neg_pow]
  ring

theorem normalized_dimer_physical (p : ℕ) : Physical p (normalizedDimer (p-1)) := by
  intro i j hne
  have he : Equiv.swap i j=Equiv.swap (0:Fin 2) 1 := by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact (hne rfl).elim | exact Equiv.swap_comm _ _
  have ha : rename (Equiv.swap (0:Fin 2) 1) delta= -delta :=
    JainDifferenceParity.difference_rename_swap _ _
  unfold normalizedDimer
  rw [he,map_mul,rename_C,map_pow,ha,neg_pow]
  ring

theorem normalized_triple_character (p : ℕ) (σ : Equiv.Perm (Fin 3)) :
    rename σ (normalizedTriple (p-1))=character p σ • normalizedTriple (p-1) :=
  physical_full_character (normalized_triple_physical p) σ

theorem normalized_dimer_character (p : ℕ) (σ : Equiv.Perm (Fin 2)) :
    rename σ (normalizedDimer (p-1))=character p σ • normalizedDimer (p-1) :=
  physical_full_character (normalized_dimer_physical p) σ

theorem physical_smul {p : ℕ} {f : P s} (hf : Physical p f) (c : ℂ) :
    Physical p (c • f) := by
  intro i j hij
  rw [map_smul,hf i j hij,mul_smul_comm]

end
end FQHEResearch.StaticD05
