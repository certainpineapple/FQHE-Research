import FQHEResearch.JainA05RankStabilityLaurent

/-! Paper I, §11, Eq. (min:tensor), prior to dropping negative
indices. The row set of the external wedge has size 2n−s. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {K J M E : Type*} [LinearOrder K] [Fintype K]
  [Fintype M] [AddCommGroup E] [Module ℂ E] {n c : ℕ}

theorem word_card (R : J → Matrix K K ℂ) (u : List J)
    {t s : Finset K} (h : word R u t s ≠ 0) : t.card = s.card := by
  induction u generalizing t with
  | nil =>
    have he : t = s := by
      by_contra he
      simp [word, Matrix.one_apply, he] at h
    rw [he]
  | cons j u ih =>
    by_contra he
    apply h
    change (rho (R j) * word R u) t s = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : word R u b s = 0
    · rw [hb, mul_zero]
    have hc := ih hb
    suffices rho (R j) t b = 0 by rw [this, zero_mul]
    simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    rw [show elementary i k t b = 0 by
      by_contra hk
      exact he ((elementary_card hk).trans hc), mul_zero]

noncomputable def fullTerm (p : ℕ) (u : List ℕ+) (P : Finset (Fin (2*n)) → E)
    (T : Finset (Fin (2*(n+c)))) : E :=
  ∑ b : Finset (Fin (2*n)), word (laurentDown n c p) u T (b.map (embed n c)) •
    (orientation bᶜ • ∑ a, word (up n) u a bᶜ • P a)

noncomputable def fullTensor (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (T : Finset (Fin (2*(n+c)))) : E :=
  fullTerm p [] P T + ∑ m, ((-(p : ℂ))^(parts m).length / (zMu (parts m) : ℂ)) •
    fullTerm p (parts m) P T

theorem fullTensor_map (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (t : Finset (Fin (2*n))) :
    fullTensor p parts P (t.map (embed n c)) = rowTensor p parts P t := by
  simp only [fullTensor, fullTerm, laurent_word, rowTensor]
  simp [word, Matrix.one_apply, ite_smul]

theorem fullTensor_card (p s : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (hc : ∀ a, P a ≠ 0 → a.card = s) (T : Finset (Fin (2*(n+c))))
    (ht : T.card + s ≠ 2*n) : fullTensor p parts P T = 0 := by
  have hz (u) : fullTerm p u P T = 0 := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : word (laurentDown n c p) u T (b.map (embed n c)) = 0
    · rw [hb, zero_smul]
    have hw := word_card _ _ hb
    rw [Finset.card_map] at hw
    have hv : (∑ a, word (up n) u a bᶜ • P a) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : P a = 0
      · rw [ha, smul_zero]
      have he : word (up n) u a bᶜ = 0 := by
        by_contra he
        have hj := word_card _ _ he
        have hk := hc a ha
        have hh := b.card_add_card_compl
        rw [Fintype.card_fin] at hh
        omega
      rw [he, zero_smul]
    rw [hv, smul_zero, smul_zero]
  simp only [fullTensor, hz, smul_zero, Finset.sum_const_zero, add_zero]

theorem fullTensor_mem (p : ℕ) (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (T : Finset (Fin (2*(n+c)))) :
    fullTensor p parts P T ∈ Submodule.span ℂ (Set.range P) := by
  let U := Submodule.span ℂ (Set.range P)
  have h (u) : fullTerm p u P T ∈ U := by
    refine U.sum_mem fun b _ => U.smul_mem _ (U.smul_mem _ ?_)
    exact U.sum_mem fun a _ => U.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
  exact U.add_mem (h _) (U.sum_mem fun _ _ => U.smul_mem _ (h _))

theorem fullTensor_span (p s t : ℕ)
    (hn : (p+1)*s + (t+s-p*s.choose 2+1) + 2 ≤ n)
    (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (hgrade : ∀ a, P a ≠ 0 → weight rowWeight a + p*s.choose 2 = t+s) :
    Submodule.span ℂ (Set.range (fullTensor (c := c) p parts P)) =
      Submodule.span ℂ (Set.range P) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨T,rfl⟩
    exact fullTensor_mem p parts P T
  · rw [← projected_span p s t hn parts P hgrade]
    exact Submodule.span_mono (by
      rintro _ ⟨a,rfl⟩
      exact ⟨a.map (embed n c), fullTensor_map p parts P a⟩)

end FQHEResearch.JainA05RankStability.Exterior
