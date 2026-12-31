import FQHEResearch.StaticD06Carry
import FQHEResearch.StaticD06RowMass

/-! The contact as a sum over the entire triangular occupation grid.
The right edge uses the same cells in reverse order. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

theorem sum_triangle (M : ℕ) (f : Degrees → ℝ) :
    (∑ a ∈ grid M, f a) =
    ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M-j+1), f (j,k) := by
  rw [grid,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_filter]
  have he : (Finset.range (M+1)).filter (fun k => j+k ≤ M) = Finset.range (M-j+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range] at *
    omega
  rw [he]

theorem contact_triangle {p M : ℕ} {f : P 4} {F : Wave 4} (hm : p ≤ M) (hf : F ∈ Lifts M f)
    (e : Edge) :
    oscillatorContact p M e F =
      ∑ a ∈ grid (M+4), cellCost p M a.1 a.2 (readCell e M a.1 a.2 F) := by
  rw [oscillatorContact,sum_triangle]
  have hs : Finset.range (p+2) ⊆ Finset.range (M+4+1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hs (by
    intro q _ h
    rw [Finset.mem_range] at h
    exact Finset.sum_eq_zero fun _ _ => cell_cutoff (by omega : p+2 ≤ q) _ _ _)]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have h : q ≤ M+2 := by omega
  exact sum_cellCost p h (fun c i => (output_grade h h e c i hf).1)

theorem sum_swap_grid (M : ℕ) (g : Degrees → ℝ) :
    (∑ a ∈ grid M, g a) = ∑ a ∈ grid M, g a.swap := by
  symm
  have h (a : Degrees) (ha : a ∈ grid M) : a.swap ∈ grid M := by
    rw [mem_grid] at ha ⊢
    simpa only [Prod.fst_swap,Prod.snd_swap,add_comm] using ha
  refine Finset.sum_bij (fun a _ => a.swap) h ?_ ?_ (fun _ _ => rfl)
  · exact fun _ _ _ _ he => Prod.swap_injective he
  · exact fun b hb => ⟨b.swap,h b hb,Prod.swap_swap _⟩

def good (p : ℕ) (a : Degrees) : Prop := a.1%2 = (p-1)%2 ∧ a.2%2 = (p-1)%2
instance (p : ℕ) (a : Degrees) : Decidable (good p a) := by unfold good; infer_instance

def allowed (p M : ℕ) := (grid M).filter (good p)
def shift (a : Degrees) : Degrees := (a.1+2,a.2+2)
def lifted (p M : ℕ) := (allowed p M).image shift

theorem shift_inj : Function.Injective shift := by
  rintro ⟨j,k⟩ ⟨l,m⟩
  simp [shift]

theorem lifted_subset (p M : ℕ) : lifted p M ⊆ grid (M+4) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  have h := mem_grid.mp (Finset.mem_filter.mp hb).1
  rw [mem_grid,shift]; dsimp; omega

theorem sum_lifted (p M : ℕ) (g : Degrees → ℝ) :
    (∑ a ∈ lifted p M, g a) = ∑ a ∈ allowed p M, g (shift a) :=
  Finset.sum_image shift_inj.injOn

end
end FQHEResearch.StaticD06
