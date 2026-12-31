import FQHEResearch.ChargedB09Rank
import FQHEResearch.ChargedB09Point0
import FQHEResearch.ChargedB09Point1
import FQHEResearch.ChargedB09Point2
import FQHEResearch.ChargedB09Point3

/-! Separation of the last singlet in the four electronic coordinates.
All eight retained contact readings vanish on the same integral input. -/

namespace FQHEResearch.ChargedB09
open States Module

noncomputable section

def witness := sample double (ket ℂ d)

theorem relation_eq {y : Probe → ℂ} {w x z t : ℂ}
    (h₀ : y p0 = w) (h₁ : y p1 = x) (h₂ : y p2 = z) (h₃ : y p3 = t) :
    relation y = 555653*w + 2038020*x + 24059*z + 35035*t := by
  rw [relation,h₀,h₁,h₂,h₃]

theorem witness_missing : missing witness = 38906285516072749426944600000000 := by
  rw [witness, missing_sample]
  refine (relation_eq (y := fun p => pairing (liftRows (ket ℂ d)) (double p))
    Point0.read Point1.read Point2.read Point3.read).trans ?_
  norm_num

theorem witness_separates (bound : ℕ → Prop) :
    witness ∈ last ∧ witness ∉ first bound := by
  constructor
  · exact Submodule.subset_span ⟨_,d_valid,d_highest,double_passes,rfl⟩
  · intro h
    have hz : missing witness = 0 := first_le bound h
    rw [witness_missing] at hz
    norm_num at hz

theorem double_rank {bound : ℕ → Prop} (hb : bound 2) :
    finrank ℂ (first bound ⊔ last : Submodule ℂ Sample) = 4 := by
  obtain ⟨hl,hn⟩ := witness_separates bound
  have hs : first bound < first bound ⊔ last := by
    refine lt_of_le_of_ne le_sup_left (fun he => hn ?_)
    rw [he]
    exact (show last ≤ first bound ⊔ last from le_sup_right) hl
  have hm := Submodule.finrank_lt_finrank_of_lt hs
  rw [single_rank hb] at hm
  have hu := (first bound ⊔ last : Submodule ℂ Sample).finrank_le
  have hd : finrank ℂ Sample = 4 := by simp [Sample,Three,finrank_prod]
  rw [hd] at hu
  exact le_antisymm hu hm

theorem singlet_ranks :
    finrank ℂ (first (· ≤ 2)) = 3 ∧
    finrank ℂ (first (fun _ => True)) = 3 ∧
    finrank ℂ (first (· ≤ 2) ⊔ last : Submodule ℂ Sample) = 4 :=
  ⟨single_rank (by decide),single_rank trivial,double_rank (by decide)⟩

end

end FQHEResearch.ChargedB09
