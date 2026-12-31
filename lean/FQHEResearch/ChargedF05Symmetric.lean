import FQHEResearch.ChargedF05OrbitErase

/-! Generation of symmetric polynomials by power sums, uniformly in
the number of particles. -/

open MvPolynomial Finset Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n : ℕ}

theorem avg_mem (A : Subalgebra ℂ (V n)) (hA : ∀ a, powers n a ∈ A) (z : ℂ)
    (d : Fin n →₀ ℕ) : average (monomial d z) ∈ A := by
  suffices ∀ m : ℕ, ∀ d : Fin n →₀ ℕ, d.support.card = m →
      average (monomial d z) ∈ A from this _ d rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm
    by_cases he : d.support = ∅
    · have hz : d = 0 := Finsupp.support_eq_empty.mp he
      rw [hz,average]
      exact A.sum_mem fun σ _ => by
        rw [← C_apply,rename_C]
        exact A.algebraMap_mem _
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    let e := d.erase i
    have hs : e.support.card < m := by
      rw [← hm,show e.support = d.support.erase i from Finsupp.support_erase]
      exact card_erase_lt_of_mem hi
    have hn : i ∉ e.support := by simp [e]
    have hb : ∑ l ∈ e.support, average (X l ^ d i * monomial e z) ∈ A := by
      apply A.sum_mem
      intro l hl
      rw [avg_lower]
      refine ih _ ?_ _ rfl
      refine lt_of_le_of_lt (card_le_card ?_) hs
      intro b hb
      rcases mem_union.mp (Finsupp.support_add hb) with h|h
      · have h' : b = l := by
          by_contra h'
          exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne (Ne.symm h'))
        exact h'.symm ▸ hl
      · exact h
    have H := A.sub_mem (A.mul_mem (hA (d i)) (ih _ hs e rfl)) hb
    rw [avg_split e _ _ i hn,add_sub_cancel_left,avg_lower,Finsupp.single_add_erase] at H
    have hc : ((e.supportᶜ).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i,mem_compl.mpr hn⟩).ne'
    simpa only [inv_smul_smul₀ hc] using A.smul_mem H (((e.supportᶜ).card:ℂ)⁻¹)

theorem sym_mem (A : Subalgebra ℂ (V n)) (hA : ∀ a, powers n a ∈ A) (F : V n)
    (h : Sym F) : F ∈ A := by
  have hF : average F ∈ A := by
    rw [F.as_sum,average]
    simp only [map_sum]
    rw [sum_comm]
    exact A.sum_mem fun d _ => avg_mem A hA _ _
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold Sym at h
  simp only [average,h,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ] at hF
  simpa only [inv_smul_smul₀ hc] using A.smul_mem hF (Fintype.card (Perm (Fin n)) : ℂ)⁻¹

def realizeFree (n : ℕ) : MvPolynomial ℕ ℂ →ₐ[ℂ] V n := aeval (powers n)

theorem realizeFree_exists (F : V n) (h : Sym F) : ∃ H, realizeFree n H = F :=
  sym_mem (realizeFree n).range (fun a => ⟨X a,by simp [realizeFree]⟩) F h

end FQHEResearch.OrbitalWindow.Mark
