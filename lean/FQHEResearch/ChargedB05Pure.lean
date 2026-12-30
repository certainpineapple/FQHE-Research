import FQHEResearch.ChargedB05Sorted

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial PowerQP

variable {p m q : ℕ}

/-- Only the orbitals eligible for the B.12 promotion occur. In
particular U_{m+2} is absent from all three inputs. -/
def Eligible (D m : ℕ) (r : Row) : Prop :=
  (∃ j ≤ m, r=e j) ∨ (∃ s ≤ m+1, r=second (ratio D m) s)

theorem eligible_inputs (p : ℕ) (hm : 1 ≤ m) (hq : q=2*m+1)
    (i : Fin (q+1)) :
    Eligible (p*q) m (rowsA p m q i) ∧ Eligible (p*q) m (rowsB p m q i) ∧
      Eligible (p*q) m (rowsD p m q i) := by
  simp only [rowsA,rowsB,rowsD,blockRows]
  refine ⟨?_,?_,?_⟩ <;> split_ifs <;>
    first | (refine Or.inl ⟨_,?_,rfl⟩; omega) | (refine Or.inr ⟨_,?_,rfl⟩; omega)

theorem Eligible.low {D : ℕ} {r : Row} (h : Eligible D m r) :
    r ∈ chargedOriginalRowSpace m (D:ℂ) := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨s,hs,rfl⟩
  · exact e_low D hj
  have hg := grade_second (ratio D m) s
  have ha (i : ℕ) (hi : m+1 ≤ i) :
      (second (ratio D m) s).1.coeff i = 0 := by
    by_contra h
    have := hg.1 i h
    omega
  have hb (i : ℕ) (hi : m+2 ≤ i) :
      (second (ratio D m) s).2.coeff i = 0 := by
    by_contra h
    have := hg.2 i h
    omega
  exact ⟨fun i hi=>ha i (by omega),fun i hi=>hb i (by omega),
    by rw [ha _ le_rfl,hb _ le_rfl,mul_zero]⟩

theorem eligible_physical (R : Fin (q+1) → Row) (hR : ∀ i, Eligible (p*q) m (R i))
    (i j : Fin (q+1)) : Physical (p*q) m (promoted p m R i j) := by
  by_cases h : j=i
  · subst j
    rw [promoted,Function.update_self]
    rcases hR i with ⟨k,hk,he⟩ | ⟨s,hs,he⟩
    · rw [he,promote_e]
      exact low_physical (Submodule.zero_mem (Shell p m q))
    · rw [he,promote_second]
      exact third_physical _ _ (by rw [natDegree_X_pow]; omega)
  rw [promoted,Function.update_of_ne h,Function.comp_apply]
  exact low_physical (hR j).low

/-- Each promoted determinant is a literal sphere integral, with
the same nonzero normalization at every occupied position. -/
def IntegralInput (p m : ℕ) (R : Fin (q+1) → Row) : Prop :=
  (∀ i, Eligible (p*q) m (R i)) ∧
    ∃ F G H : Fin (q+1) → Fin (q+1) → ℂ[X],
      (∀ i, Represents (p*q) m (promoted p m R i) (F i) (G i) (H i)) ∧
      normFactor p m q • (∑ i, actualProjection p m (F i) (G i) (H i) (occupied q)) =
        coherent p m R

theorem pure_integral (R : Fin (q+1) → Row) (hR : ∀ i, Eligible (p*q) m (R i)) :
    IntegralInput p m R := by
  choose F G H h using fun i=>spinors _ (eligible_physical R hR i)
  refine ⟨hR,F,G,H,h,?_⟩
  rw [Finset.smul_sum,coherent]
  exact Finset.sum_congr rfl fun i _=>integral_alt _ _ _ _ (h i)

theorem three_inputs (p : ℕ) (hm : 1 ≤ m) (hq : q=2*m+1) :
    IntegralInput p m (rowsA p m q) ∧ IntegralInput p m (rowsB p m q) ∧
      IntegralInput p m (rowsD p m q) :=
  ⟨pure_integral _ (fun i=>(eligible_inputs p hm hq i).1),
   pure_integral _ (fun i=>(eligible_inputs p hm hq i).2.1),
   pure_integral _ (fun i=>(eligible_inputs p hm hq i).2.2)⟩

end FQHEResearch.Exciton
