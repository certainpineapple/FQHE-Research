import FQHEResearch.ChargedExteriorContract

namespace FQHEResearch
open scoped BigOperators

def chargedTensorAlt {I : Type*} {q : ℕ} (T : (Fin q→I)→ℂ) : Prop :=
  ∀ u (i j : Fin q), i≠j → T (u ∘ Equiv.swap i j) = -T u

theorem chargedCons_swap_tail {I : Type*} {q : ℕ} (a : I) (u : Fin q→I)
    (i j : Fin q) :
    Fin.cons a (u ∘ Equiv.swap i j) =
      (Fin.cons a u) ∘ Equiv.swap i.succ j.succ := by
  funext n
  refine Fin.cases ?_ ?_ n
  · have hi0 : (0 : Fin (q+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
    have hj0 : (0 : Fin (q+1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi0 hj0, Fin.cons_zero]
  · intro k
    by_cases hi : k=i
    · subst k
      simp [Function.comp_def]
    · by_cases hj : k=j
      · subst k
        simp [Function.comp_def]
      · have hi' : k.succ≠i.succ := by simpa using hi
        have hj' : k.succ≠j.succ := by simpa using hj
        simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hi hj,
          Equiv.swap_apply_of_ne_of_ne hi' hj']

theorem chargedTensorAlt_slice {I : Type*} {q : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (hAlt : chargedTensorAlt T) (a : I) :
    chargedTensorAlt (fun u => T (Fin.cons a u)) := by
  intro u i j hne
  change T (Fin.cons a (u ∘ Equiv.swap i j)) = -T (Fin.cons a u)
  rw [chargedCons_swap_tail]
  exact hAlt (Fin.cons a u) i.succ j.succ (by simpa using hne)

theorem chargedCons_swap_head {I : Type*} {q : ℕ} (a b : I) (u : Fin q→I) :
    Fin.cons b (Fin.cons a u) =
      (Fin.cons a (Fin.cons b u)) ∘ Equiv.swap (0 : Fin (q+2)) (Fin.succ (0 : Fin (q+1))) := by
  funext n
  refine Fin.cases ?_ ?_ n
  · simp [Function.comp_def]
  · intro k
    refine Fin.cases ?_ ?_ k
    · simp [Function.comp_def]
    · intro l
      have h0 : l.succ.succ≠(0 : Fin (q+2)) := by simp
      have h1 : l.succ.succ≠Fin.succ (0 : Fin (q+1)) := by
        intro he
        exact (Fin.succ_ne_zero l) (Fin.succ_inj.mp he)
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.cons_succ]

theorem chargedTensorAlt_to_head {I : Type*} {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedHeadAlt T := by
  intro a b u
  rw [chargedCons_swap_head a b u]
  rw [hAlt (Fin.cons a (Fin.cons b u)) 0 (Fin.succ 0) (by simp), neg_neg]

theorem chargedTensorAlt_contract {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+1)→I)→ℂ) (hAlt : chargedTensorAlt T) (f : I→ℂ) :
    chargedTensorAlt (chargedContract f T) := by
  classical
  intro u i j hne
  simp only [chargedContract, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  have h := chargedTensorAlt_slice T hAlt a u i j hne
  change T (Fin.cons a (u ∘ Equiv.swap i j)) = -T (Fin.cons a u) at h
  rw [h, mul_neg]

/-- Exact induction step for B01: after pair f,g, the alternating
tensor has common kernel for the two new covectors and all old ones. -/
theorem chargedPairContract_all_kernel
    {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (f g : I→ℂ) (old : Finset (I→ℂ))
    (hOld : ∀ v∈old, chargedContract v T=0) :
    let R := chargedContract g (chargedContract f T)
    chargedTensorAlt R ∧ chargedContract f R=0 ∧ chargedContract g R=0 ∧
      ∀ v∈old, chargedContract v R=0 := by
  classical
  let R := chargedContract g (chargedContract f T)
  have hp : chargedTensorAlt (chargedContract f T) := chargedTensorAlt_contract T hAlt f
  have ht := chargedTensorAlt_to_head T hAlt
  have htail : ∀ i j k u,
      T (Fin.cons i (Fin.cons j (Fin.cons k u))) =
      -T (Fin.cons i (Fin.cons k (Fin.cons j u))) := by
    intro i j k u
    exact chargedTensorAlt_to_head (fun v => T (Fin.cons i v))
      (chargedTensorAlt_slice T hAlt i) j k u
  obtain ⟨hf,hg⟩ := chargedPairContract_kills_both T f g ht htail
  refine ⟨chargedTensorAlt_contract _ hp g,hf,hg,?_⟩
  intro v hv
  have hv' := chargedContract_preserves_kernel T ht v f (hOld v hv)
  exact chargedContract_preserves_kernel _ (chargedTensorAlt_to_head _ hp) v g hv'

end FQHEResearch
