import FQHEResearch.StaticD06Statistics

/-! Reconstruction of matching-band polynomials. Every transposition
preserves the range of this orthogonal projection. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane MvPolynomial
noncomputable section

def project (p M : ℕ) (f : P 4) :=
  ∑ s ∈ slots p, C (pairing M (basis M s) f) * basis M s

theorem project_eq (p M : ℕ) (f : P 4) :
    project p M f = synth p M (analyze p M f) := by
  unfold project synth
  exact Finset.sum_congr rfl fun s hs => by rw [analyze,if_pos hs]

theorem project_sum {ι : Type} (p M : ℕ) (S : Finset ι) (f : ι → P 4) :
    project p M (∑ i ∈ S, f i) = ∑ i ∈ S, project p M (f i) := by
  simp only [project,pairing_sum,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem project_scale (p M : ℕ) (a : ℂ) (f : P 4) :
    project p M (C a * f) = C a * project p M f := by
  simp only [project,pairing_mul,map_mul,mul_assoc,Finset.mul_sum]

variable {p M : ℕ}

theorem project_basis (hm : 2*cutoff p < M) {s : Slot} (hs : s ∈ slots p) :
    project p M (basis M s) = basis M s := by
  rw [project,Finset.sum_eq_single_of_mem s hs]
  · rw [basis_gram hm hs hs,if_pos rfl,map_one,one_mul]
  · intro r hr hne
    rw [basis_gram hm hr hs,if_neg hne,map_zero,zero_mul]

theorem project_synth (hm : 2*cutoff p < M) (x : Band) :
    project p M (synth p M x) = synth p M x := by
  rw [synth,project_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [project_scale,project_basis hm hs]

theorem project_swap (hm : 2*cutoff p < M) (x : Band) (i l : Fin 4) :
    project p M (rename (Equiv.swap i l) (synth p M x)) =
      rename (Equiv.swap i l) (synth p M x) := by
  rw [synth,map_sum,project_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨t,j,k⟩ hs
  obtain ⟨f,hf⟩ := swap_frame i l t
  have hh : moved f j k ∈ slots p := (move_slots _ _ _ _).mpr (mem_slots.mp hs)
  rw [map_mul,rename_C,change_basis (Equiv.swap i l).injective hf,
    project_scale,project_scale,project_basis hm hh]

theorem swap_pairing (i l : Fin 4) (M : ℕ) (x y : P 4) :
    pairing M x (rename (Equiv.swap i l) y) =
      pairing M (rename (Equiv.swap i l) x) y := by
  rw [← rename_pairing (Equiv.swap i l).injective M x,rename_rename]
  have h : Equiv.swap i l ∘ Equiv.swap i l = id := by funext a; simp
  rw [h,rename_id]
  rfl

end
end FQHEResearch.StaticD06
