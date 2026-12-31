import FQHEResearch.JainK01Promotion
import FQHEResearch.JainK01Sample

/-! Appendix C. Enumerating the replacement of a displacement-one
row by a displacement-two row exhausts the untruncated degree 72. -/

open Equiv Finset
namespace FQHEResearch.JainK01Columns
open FQHEResearch
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Cost
open JainK01Witness JainK01Promotion JainK01Exact JainK01Expansion JainA08Orbit

def labels (j : Fin 9) : Index 8 → Label := label ∘ select (JainK01Sample.rows j.val) 9
noncomputable def col (j : Fin 9) := column 2 (labels j)

theorem replace (a b : Fin 3) :
    ∃ j : Fin 9, univ.image (labels j) =
      insert (2+b.val,b) (ground.erase (1+a.val,a)) := by
  refine ⟨⟨3*(2-a.val)+b.val,by omega⟩,?_⟩
  fin_cases a <;> fin_cases b <;> decide

theorem order {a : Index 8 → Label} (ha : Function.Injective a) (hg : grade 2 72 a) :
    ∃ j : Fin 9, ∃ σ : Perm (Index 8), a = labels j ∘ σ := by
  have hs : (univ.image a).card = 9 := by rw [card_image_of_injective _ ha]; simp [Index]
  obtain ⟨⟨u,r⟩,⟨v,s⟩,hr,ht,h⟩ := promotion hs (cost_sum ha hg)
  simp only [cost] at hr ht
  have hu : u = 1+r.val := by omega
  have hv : v = 2+s.val := by omega
  subst u v
  obtain ⟨j,hj⟩ := replace r s
  have he (i : Index 8) : ∃ k, labels j k = a i := by
    have hi : a i ∈ univ.image (labels j) := by
      rw [hj,← h]
      exact mem_image_of_mem _ (mem_univ _)
    simpa only [mem_image,mem_univ,true_and] using hi
  choose σ hσ using he
  have hi : Function.Injective σ := by
    intro i k he
    apply ha
    rw [← hσ,← hσ,he]
  exact ⟨j,Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),
    funext fun i => (hσ i).symm⟩

theorem all_columns : graded 8 2 72 ≤ Submodule.span ℂ (Set.range col) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,ha,hg,rfl⟩
  obtain ⟨j,σ,rfl⟩ := order ha hg
  have he : column 2 (labels j ∘ σ) = character 2 σ • col j := by
    funext x
    rw [col,column,column,← Function.comp_assoc,slater_expansion,permute_rows,
      Pi.smul_apply,smul_eq_mul,slater_expansion]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

end FQHEResearch.JainK01Columns
