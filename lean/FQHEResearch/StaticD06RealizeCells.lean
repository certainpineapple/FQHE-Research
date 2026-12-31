import FQHEResearch.StaticD06Block
import FQHEResearch.StaticD06Build

/-! Every assignment with the prescribed lowest coordinate is attained,
with no residual components in the discarded sectors. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

def Supported (p M : ℕ) (t : I) (F : Wave 4) :=
  ∀ a ∈ grid (M+4), a ∉ lifted p M → readCell (left t) M a.1 a.2 F = 0

theorem sample_build {j k M : ℕ} (h : j+k ≤ M) (t : I) (Z : Degrees → Cell) :
    sample t M j k (build M t Z) = Z (j,k) := by
  funext b c
  have hn := Complex.ofReal_ne_zero.mpr (root_pos M (t,j,k)).ne'
  rw [sample,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    build_raw (by omega : j+2+(k+2) ≤ M+4) t Z b c (by omega) (by omega),
    if_pos (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,mul_div_cancel₀ _ hn]

theorem build_supported {p M : ℕ} (t : I) (Z : Degrees → Cell)
    (hz : ∀ a ∉ allowed p M, Z a = 0) : Supported p M t (build M t Z) := by
  rintro ⟨q,r⟩ ha hn
  have h : q+r ≤ M+4 := mem_grid.mp ha
  funext b c
  change readCell (left t) M q r _ b c = 0
  by_cases hv : 2 ≤ q+arity b ∧ 2 ≤ r+arity c
  · rw [build_raw h t Z b c hv.1 hv.2]
    split
    · have hu : (q-2,r-2) ∉ allowed p M := fun he =>
        hn (Finset.mem_image.mpr ⟨_,he,by simp only [shift,Prod.mk.injEq]; omega⟩)
      simp [hz _ hu]
    · rfl
  · rw [readCell,if_neg hv]

theorem realize_cells {p M : ℕ} {f : P 4} (hp : 3 ≤ p) (hs : Physical p f)
    (hf : Relative 4 M f) (t : I) (Z : Degrees → Cell)
    (hz : ∀ a ∈ allowed p M, Z a low low = coefficient M t f a) :
    ∃ F ∈ Lifts M f, Supported p M t F ∧
      ∀ a ∈ allowed p M, sample t M a.1 a.2 F = Z a := by
  let U := fun a => if a ∈ allowed p M then Z a else 0
  refine ⟨build M t U,build_lift hf t U ?_,build_supported t U (fun _ h => if_neg h),?_⟩
  · intro a ha
    unfold U
    split
    · exact hz a ‹_›
    · symm
      change coefficient M t f a = 0
      exact Classical.byContradiction fun h => ‹a ∉ allowed p M›
        (Finset.mem_filter.mpr ⟨ha,coefficient_parity hp hs ha h⟩)
  · intro a ha
    rw [sample_build (mem_grid.mp (Finset.mem_filter.mp ha).1)]
    exact if_pos ha

end
end FQHEResearch.StaticD06
