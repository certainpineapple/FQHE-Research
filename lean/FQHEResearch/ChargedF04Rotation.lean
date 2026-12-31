import FQHEResearch.ChargedF04Support
import FQHEResearch.ChargedB04Jastrow

/-! The infinitesimal sphere action descends to the support of an
invariant space. No individual vector is required to be a singlet. -/

open MvPolynomial
namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal SingleQP

variable {n u r M : ℕ}

def Invariant (M : ℕ) (S : Submodule ℂ (P n)) : Prop :=
  ∀ a f, f ∈ S → electron a M f ∈ S

theorem reconstruct (e : Split n u r) (f : P n) :
    f = ∑ d ∈ (separate e f).support, rename (outIdx e) (monomial d 1) *
      rename (inIdx e) (coefficient e d f) := by
  apply JainA05Detector.coefficient_ext e
  intro b
  rw [map_sum]
  simp only [coefficient_pure,coeff_monomial]
  by_cases hb : b ∈ (separate e f).support
  · simp [ite_smul,hb]
  · have hz : coefficient e b f = 0 := not_ne_iff.mp (mt mem_support_iff.mpr hb)
    simp [ite_smul,hb,hz]

theorem slot_pure (a : Axis) {j : Fin (u+1) → Fin (n+1)} (hj : Function.Injective j)
    (i : Fin (u+1)) (g : P u) (f : P n) (hf : chargedPartial (j i) f = 0) :
    slot (j i) (axisRow a M) (rename j g * f) =
      rename j (slot i (axisRow a M) g) * f := by
  cases a <;>
    simp only [slot_up,slot_down,chargedPartial_mul,partial_inject hj,hf,map_sub,map_pow,
      map_mul,rename_C,rename_X] <;> ring

theorem electron_pure (e : Split n u r) (a : Axis) (M : ℕ) (f : P u) (g : P r) :
    electron a M (rename (outIdx e) f * rename (inIdx e) g) =
      rename (outIdx e) (electron a M f) * rename (inIdx e) g +
      rename (outIdx e) f * rename (inIdx e) (electron a M g) := by
  rw [electron_apply,← Equiv.sum_comp e.symm,Fintype.sum_sum_type,
    electron_apply,electron_apply,map_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => slot_pure a (outIdx_inj e) i f _
      (partial_other _ _ (fun j => (idx_ne e i j).symm) _)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm,mul_comm (rename (outIdx e) f)]
    exact slot_pure a (inIdx_inj e) i g _ (partial_other _ _ (fun j => idx_ne e j i) _)

theorem support_invariant (e : Split n u r) {S : Submodule ℂ (P n)} (hs : Invariant M S) :
    Invariant M (support e S) := by
  intro a
  change support e S ≤ (support e S).comap (electron a M)
  apply support_le.mpr
  intro f hf d
  change electron a M (coefficient e d f) ∈ support e S
  have he : coefficient e d (electron a M f) - electron a M (coefficient e d f) ∈
      support e S := by
    rw [reconstruct e f,map_sum,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro b _
    rw [electron_pure,map_add,coefficient_pure,coefficient_pure,coefficient_pure,
      map_smul,add_sub_cancel_right]
    exact Submodule.smul_mem _ _ (slice_mem e hf b)
  simpa using (support e S).sub_mem (slice_mem e (hs a f hf) d) he

end FQHEResearch.ParticleSupport
