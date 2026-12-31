import FQHEResearch.JainK02Before

/-! Recover every homogeneous determinant from the
multiplication-first columns of its degree. -/

namespace FQHEResearch.JainK02Before
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Local JainA02PhysicalDelta

variable {k t : ℕ}

theorem take_ordinary (t : ℕ) (a : Index k → Label) :
    takeDegree t (column 2 a) ∈ cols k t := by
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp
    (ordinary_span (a i))
  let T := (alt k 2).compMultilinearMap (tensor (Delta k ^ 2))
  have he : (fun i => ∑ l ∈ (c i).support, c i l • pre l) = ordinary ∘ a := funext hc
  rw [column,slater_alt (by decide : 1 ≤ 2)]
  change takeDegree t (T (ordinary ∘ a)) ∈ cols k t
  rw [← he,T.map_sum_finset (α:=fun _ => Label) (fun i l => c i l • pre l)
    (fun i => (c i).support),map_sum]
  apply Submodule.sum_mem
  intro l _
  rw [T.map_smul_univ (fun i => c i (l i)) (fun i => pre (l i)),map_smul]
  apply Submodule.smul_mem
  change takeDegree t (alt k 2 (applyRows (pre ∘ l) (Delta k ^ 2))) ∈ cols k t
  rw [← slater_alt (by decide : 1 ≤ 2)]
  exact take t l

theorem fixed (f : Coeffs k) (h : ∀ x, f x ≠ 0 → ∑ i, x i = t) :
    takeDegree t f = f := by
  funext x
  change (if ∑ i, x i = t then f x else 0) = f x
  split
  · rfl
  next he => exact (not_ne_iff.mp (mt (h x) he)).symm

theorem span (k t : ℕ) : graded k 2 t = cols k t := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,_,hg,rfl⟩
    have h := take_ordinary t a
    rw [fixed _ (fun x hx => Nat.add_right_cancel ((column_grade _ _ hx).trans hg.symm))] at h
    exact h
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,_,hg,rfl⟩
    have h : col a ∈ full k 2 := by
      rw [col,slater_alt (by decide : 1 ≤ 2)]
      exact alt_tensor_mem (by decide) _ fun i => pre_mem (a i)
    have hf := takeDegree_mem t h
    rw [fixed _ (fun x hx => Nat.add_right_cancel ((pre_degree _ _ hx).trans hg.symm))] at hf
    exact hf

end FQHEResearch.JainK02Before
