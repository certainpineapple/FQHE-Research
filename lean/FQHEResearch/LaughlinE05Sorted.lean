import FQHEResearch.LaughlinE05FifthKernel
import Mathlib.Data.Fin.Tuple.Sort

namespace FQHEResearch.LaughlinE05
open Finset Equiv
noncomputable section

variable {a n : ℕ}

abbrev Ordered (a n : ℕ) := {f : Fin a → Fin n // StrictMono f}
abbrev Distinct (a n : ℕ) := {f : Fin a → Fin n // Function.Injective f}

def orderedPerm (a n : ℕ) : Perm (Fin a) × Ordered a n ≃ Distinct a n := by
  classical
  let F : Perm (Fin a) × Ordered a n → Distinct a n :=
    fun ⟨σ,f⟩ => ⟨f.val ∘ σ, f.property.injective.comp σ.injective⟩
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨σ,f⟩ ⟨τ,g⟩ he
    have he' : f.val ∘ σ = g.val ∘ τ := congrArg Subtype.val he
    have hm : (f.val ∘ σ) ∘ σ.symm = (f.val ∘ σ) ∘ τ.symm := by
      apply Tuple.unique_monotone
      · simpa only [Function.comp_def,Equiv.apply_symm_apply] using f.property.monotone
      · rw [he']
        simpa only [Function.comp_def,Equiv.apply_symm_apply] using g.property.monotone
    have hfg : f = g := by
      apply Subtype.ext
      funext i
      have := congrFun hm i
      simpa only [Function.comp_def,Equiv.apply_symm_apply,he'] using
        this.trans (congrFun (congrArg (fun z => z ∘ τ.symm) he') i)
    subst g
    have hστ : σ=τ := by
      apply Equiv.ext
      intro i
      exact f.property.injective (congrFun he' i)
    subst τ
    rfl
  · intro f
    let σ := Tuple.sort f.val
    have hm : StrictMono (f.val ∘ σ) := by
      intro i j hij
      exact lt_of_le_of_ne (Tuple.monotone_sort f.val hij.le)
        (f.property.ne (σ.injective.ne hij.ne))
    refine ⟨(σ.symm,⟨_,hm⟩),?_⟩
    apply Subtype.ext
    funext i
    exact congrArg f.val (σ.apply_symm_apply i)

theorem sum_ordered {a n : ℕ} (F : (Fin a → Fin n) → ℝ)
    (hp : ∀ (σ : Perm (Fin a)) f, F (f ∘ σ) = F f)
    (hz : ∀ f, ¬ Function.Injective f → F f = 0) :
    (∑ f, F f) = (Fintype.card (Perm (Fin a)):ℝ) * ∑ f : Ordered a n, F f.val := by
  classical
  have h : (∑ f : Distinct a n, F f.val) = ∑ f : Fin a → Fin n, F f := by
    rw [← Finset.sum_subtype (univ.filter Function.Injective) (by simp) F]
    apply sum_subset (filter_subset _ _)
    intro f _ hf
    apply hz
    simpa using hf
  rw [← h,← Equiv.sum_comp (orderedPerm a n)]
  simp only [Fintype.sum_prod_type]
  change (∑ σ : Perm (Fin a), ∑ f : Ordered a n, F (f.val ∘ σ)) = _
  simp only [hp,sum_const,card_univ,nsmul_eq_mul]

end
end FQHEResearch.LaughlinE05
