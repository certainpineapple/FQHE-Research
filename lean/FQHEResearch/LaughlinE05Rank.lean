import FQHEResearch.LaughlinE05TopSpan

namespace FQHEResearch.LaughlinE05
open Module
noncomputable section

variable {r L ℓ : ℕ}

def newSpace (r L : ℕ) : Submodule ℝ (TopRing r L) :=
  ((tail (symG r r) L).restrictScalars ℝ).map (topMap r L).toLinearMap

theorem newSpace_span (hr : 2 ≤ r) (L : ℕ) :
    newSpace r L = Submodule.span ℝ (Set.range (newCondition r L)) := by
  let S := Submodule.span ℝ (Set.range (newCondition r L))
  let I : Ideal (Sym r) :=
    { carrier := {x | ∀ p : Sym r, topMap r L p * topMap r L x ∈ S}
      zero_mem' := by intro p; simp
      add_mem' := by
        intro x y hx hy p
        rw [map_add,mul_add]
        exact S.add_mem (hx p) (hy p)
      smul_mem' := by
        intro a x hx p
        rw [smul_eq_mul,map_mul,← mul_assoc,← map_mul]
        exact hx _ }
  have hi : tail (symG r r) L ≤ I := by
    apply tail_le.mpr
    intro j hj
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact fun p => multiplier_span hr p i
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have hm := hi hx 1
    rw [map_one,one_mul] at hm
    exact hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨symG r r (L+i.val),mem_tail _ (by omega : L ≤ L+i.val),rfl⟩

theorem newSpace_rank (hr : 2 ≤ r) (L : ℕ) : finrank ℝ (newSpace r L) = L+1 := by
  rw [newSpace_span hr,finrank_span_eq_card (newCondition_independent hr L),
    Fintype.card_fin]

theorem lower_eq_topExterior (hr : 2 ≤ r) (hw : ℓ = L+r*(r-1)) :
    lower (symG r 1) (symG r r) r ℓ r = topExterior (symH r) r L := by
  have he : r*(r-1) = r*(r-1-1)+r := by
    rw [← Nat.mul_succ,show (r-1-1).succ = r-1 by omega]
  have hs : firstIndex r ℓ (r-1) = L+r := by unfold firstIndex; omega
  have hw' : ℓ+1-r = L+(r-1)*(r-1) := by
    have hm : r*(r-1) = (r-1)*(r-1)+(r-1) := by
      rw [← Nat.succ_mul,show (r-1).succ = r by omega]
    omega
  letI : Algebra ℚ (Sym r) := Algebra.compHom _ (algebraMap ℚ ℝ)
  rw [lower,hs,hw',funext (symG_one r)]
  exact sup_eq_right.mpr (truncation_le hr (symE_capped r) (sym_inverse r) (symH_zero r))

end
end FQHEResearch.LaughlinE05
