import FQHEResearch.JainA05RankStabilityTermMatch

/-! Paper I, §11. Uncollected ordered-composition version of
Eq. (min:tensor). The empty word gives the identity, and each
nonempty word has a positive denominator. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {n c D : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]

abbrev Active (D : ℕ) := Σ d : Fin D, ↥(compositions (d.val+1))

def activeWord (a : Active D) := a.2.val

omit [Module ℂ E] in
theorem active_sum (D : ℕ) (f : List ℕ+ → E) :
    (∑ d ∈ Finset.range (D+1), ∑ u ∈ compositions d, f u) =
      f [] + ∑ a : Active D, f (activeWord a) := by
  rw [Finset.sum_range_succ', add_comm, show compositions 0 = {[]} by rw [compositions], Finset.sum_singleton,
    ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  exact Finset.sum_subtype _ (by simp) f

noncomputable def orderedTensor (p D : ℕ) (P : Finset (Fin (2*n)) → E)
    (T : Finset (Fin (2*(n+c)))) : E :=
  ∑ d ∈ Finset.range (D+1), ∑ u ∈ compositions d, amplitude p u • fullTerm p u P T

theorem map_fullTerm (p : ℕ) (u : List ℕ+) (P : Finset (Fin (2*n)) → E)
    (f : E →ₗ[ℂ] ℂ) (S : Finset (Fin (2*n))) :
    f (fullTerm p u P (S.map (embed n c))) = (word (down n p) u *ᵥ
      complement ((word (up n) u)ᵀ *ᵥ (f ∘ P))) S := by
  simp only [fullTerm,laurent_word,map_sum,map_smul,smul_eq_mul,Matrix.mulVec,
    dotProduct,complement,Matrix.transpose_apply,Function.comp_apply]
  have hd : instDecidableEqFin (2*n) = (fun a b => LinearOrder.toDecidableEq a b) :=
    Subsingleton.elim _ _
  simp only [hd]

theorem map_orderedTensor (p D : ℕ) (P : Finset (Fin (2*n)) → E)
    (f : E →ₗ[ℂ] ℂ) (S : Finset (Fin (2*n))) :
    f (orderedTensor p D P (S.map (embed n c))) = (complement (f ∘ P) +
      ∑ a : Active D, amplitude p (activeWord a) •
        (word (down n p) (activeWord a) *ᵥ
          complement ((word (up n) (activeWord a))ᵀ *ᵥ (f ∘ P)))) S := by
  rw [orderedTensor,active_sum]
  simp only [map_add,map_smul,map_sum,map_fullTerm,Pi.add_apply,Pi.smul_apply,
    Finset.sum_apply]
  have he : amplitude p [] = 1 := by simp [amplitude,denominator]
  simp [he,word]

theorem ordered_span_le (p : ℕ) (hn : D < n) (P : Finset (Fin (2*n)) → E)
    (hp : ∀ a, P a ≠ 0 → weight rowWeight a ≤ D) :
    Submodule.span ℂ (Set.range P) ≤
      Submodule.span ℂ (Set.range (orderedTensor (c:=c) p D P)) := by
  let U := Submodule.span ℂ (Set.range (orderedTensor (c:=c) p D P))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s,rfl⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U (P s)).mp
  intro f hf
  have hv : ∀ a, (f ∘ P) a ≠ 0 → weight rowWeight a ≤ D := by
    intro a ha
    exact hp a fun hz => ha (by rw [Function.comp_apply,hz,map_zero])
  have he := closed_shell_vanishes p hn (activeWord (D:=D))
    (fun a => denominator (activeWord a)) (f ∘ P) hv
  apply congrFun (he ?_) s
  funext S
  refine (map_orderedTensor (c:=c) p D P f S).symm.trans ?_
  exact (U.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨S.map (embed n c),rfl⟩)

end FQHEResearch.JainA05RankStability.Exterior
