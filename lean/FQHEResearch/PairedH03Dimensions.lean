import FQHEResearch.PairedH03Alphabets

/-! Exact graded dimensions of the symmetric remainder spaces. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial

def pairSpace (a s n : ℕ) : Submodule ℂ (Poly (PairVar a s)) where
  carrier := {p | IsHomogeneous p n ∧ separate p}
  zero_mem' := ⟨(homogeneousSubmodule _ _ _).zero_mem,by simp [separate]⟩
  add_mem' := by
    rintro p q ⟨hp,hp₁,hp₂⟩ ⟨hq,hq₁,hq₂⟩
    exact ⟨hp.add hq,fun σ => by rw [map_add,hp₁,hq₁],fun σ => by rw [map_add,hp₂,hq₂]⟩
  smul_mem' := by
    rintro c p ⟨hp,h₁,h₂⟩
    exact ⟨(homogeneousSubmodule _ _ _).smul_mem _ hp,fun σ => by rw [map_smul,h₁],
      fun σ => by rw [map_smul,h₂]⟩

def tripleSpace (a l v n : ℕ) : Submodule ℂ (Poly (TripleVar a l v)) where
  carrier := {p | IsHomogeneous p n ∧ triple p}
  zero_mem' := ⟨(homogeneousSubmodule _ _ _).zero_mem,by simp [triple]⟩
  add_mem' := by
    rintro p q ⟨hp,hp₁,hp₂,hp₃⟩ ⟨hq,hq₁,hq₂,hq₃⟩
    exact ⟨hp.add hq,fun σ => by rw [map_add,hp₁,hq₁],fun σ => by rw [map_add,hp₂,hq₂],
      fun σ => by rw [map_add,hp₃,hq₃]⟩
  smul_mem' := by
    rintro c p ⟨hp,h₁,h₂,h₃⟩
    exact ⟨(homogeneousSubmodule _ _ _).smul_mem _ hp,fun σ => by rw [map_smul,h₁],
      fun σ => by rw [map_smul,h₂],fun σ => by rw [map_smul,h₃]⟩

theorem pair_dimension (a s n : ℕ) :
    Module.Finite ℂ (pairSpace a s n) ∧
    Module.finrank ℂ (pairSpace a s n) = PowerSeries.coeff ℕ n (parts a * parts s) := by
  have hw : ∀ i, 0 < twoWt a s i := by intro i; cases i <;> simp [twoWt,block]
  have h := coordinate_dimension hw (two_homogeneous a s) (two_inj a s)
    (pairSpace a s n) n (fun p => and_congr_right fun _ => (two_image p).symm)
  rw [Fintype.prod_sum_type] at h
  simpa only [twoWt,Sum.elim_inl,Sum.elim_inr,block_prod] using h

theorem triple_dimension (a l v n : ℕ) :
    Module.Finite ℂ (tripleSpace a l v n) ∧
    Module.finrank ℂ (tripleSpace a l v n) =
      PowerSeries.coeff ℕ n (parts a * (parts l * parts v)) := by
  have hw : ∀ i, 0 < threeWt a l v i := by
    rintro (i|i|i) <;> simp [threeWt,twoWt,block]
  have hi := extend_inj a (g:=twoGen l v) (two_inj l v)
  have h := coordinate_dimension hw (three_homogeneous a l v) hi
    (tripleSpace a l v n) n (fun p => and_congr_right fun _ => (three_image p).symm)
  simpa only [Fintype.prod_sum_type,threeWt,twoWt,Sum.elim_inl,Sum.elim_inr,block_prod] using h

end FQHEResearch.PairedH03
