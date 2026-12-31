import FQHEResearch.StaticD06Diagonalize

/-! The vacuum lift occupies only the lowest spin of each admissible
cell. Its coefficient is the ordinary normalized Jacobi coefficient. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

def groundVec (z : ℂ) : C3 := ![z,0,0]
def groundCell (z : ℂ) := encode (column (groundVec z))

theorem groundCell_apply (z : ℂ) (b c : Spin) :
    groundCell z b c = if b = low ∧ c = low then z else 0 := by
  rcases b with ⟨a,b⟩
  rcases c with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [groundCell,encode,insertSpin,column,groundVec,low]

theorem ground_reverse (z : ℂ) : reverseCell (groundCell z) = groundCell z := by
  funext b c
  simp [reverseCell,groundCell_apply,and_comm]

theorem lowest_zero_cell {b c : Spin} (e : Edge) (M q r : ℕ) (f : P 4)
    (h : ¬ (b = low ∧ c = low)) : readCell e M q r (lowest f) b c = 0 := by
  have hn : pattern e b c ≠ fun _ => false := by
    intro he
    have hb := spin_pattern e b c
    have hc := other_pattern e b c
    rw [he] at hb hc
    exact h ⟨hb.symm,hc.symm⟩
  simp [readCell,lowest,hn,rawCoeff,pairing_zero]

variable {M p : ℕ} {f : P 4}

theorem lowest_sample (hf : Relative 4 M f) (t : I) {a : Degrees} (ha : a ∈ grid M) :
    sample t M a.1 a.2 (lowest f) = groundCell (coefficient M t f a) := by
  funext b c
  rw [groundCell_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    exact sample_low t (lowest_mem hf) (mem_grid.mp ha)
  · rw [sample,Pi.smul_apply,Pi.smul_apply,lowest_zero_cell _ _ _ _ _ h,smul_zero]

theorem lowest_supported (hp : 3 ≤ p) (hs : Physical p f) (hf : Relative 4 M f)
    (t : I) : Supported p M t (lowest f) := by
  rintro ⟨q,r⟩ ha hn
  have h : q+r ≤ M+4 := mem_grid.mp ha
  funext b c
  change readCell (left t) M q r (lowest f) b c = 0
  by_cases hv : b = low ∧ c = low
  · obtain ⟨rfl,rfl⟩ := hv
    by_cases hh : 2 ≤ q ∧ 2 ≤ r
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hh.1
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hh.2
      have hj : j+k ≤ M := by omega
      have hg : (j,k) ∈ grid M := mem_grid.mpr hj
      have hz : coefficient M t f (j,k) = 0 := by
        by_contra hne
        exact hn (Finset.mem_image.mpr ⟨(j,k),Finset.mem_filter.mpr
          ⟨hg,coefficient_parity hp hs hg hne⟩,rfl⟩)
      have he := (sample_low t (lowest_mem hf) hj).trans hz
      rw [sample,Pi.smul_apply,Pi.smul_apply,smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (root_pos _ _).ne')
    · rw [readCell,if_neg (by simpa only [show arity low = 0 from rfl,add_zero] using hh)]
  · exact lowest_zero_cell _ _ _ _ _ hv

end
end FQHEResearch.StaticD06
