import FQHEResearch.JainA05Rotation
import FQHEResearch.JainA05SixCutoff

/-! Paper I, §8. The A01 local terms in their own group coordinates,
with both angular support and commutation with the rotation ladders. -/

namespace FQHEResearch.JainA05ParentBlocks
open JainA02PhysicalHilbert JainA02PhysicalH0 JainA02FluxBasis JainA02FluxOperators
open JainA02AngularProjector JainA02PhysicalRelative JainA02UnitaryHighestSpan
open JainA02FluxEigen JainA02LadderAlgebra JainA01HighestProjection
open JainA05Rotation JainA05Uniform JainA05Cutoff JainA06 JainA10Separation

variable {k M p T : ℕ}

noncomputable def multi (d : Direction k M) := excluded (fun _ : Unit => d)

theorem multi_mem (d : Direction k M) (r : ℕ) : descendant d r ∈ multi d :=
  Submodule.subset_span ⟨(),r,rfl⟩

theorem multi_rotation (d : Direction k M) (a : ℂ) :
    Rotational (pull (a • project (multi d))) := by
  apply rotation
  · apply span_stable
    rintro _ ⟨_,r,rfl⟩
    obtain ⟨hr,hz⟩ := (peak_mem _ _ _).mp d.peak
    change transport (raiseFlux Finset.univ) (descendant d r) ∈ multi d
    cases r with
    | zero => rw [show descendant d 0 = d.v by rfl,hr]; exact Submodule.zero_mem _
    | succ r =>
      rw [descendant,descend_raise _ _ _
        (transport_lie _ _ _ (actual_flux_lie Finset.univ)) d.v _ hr hz r]
      exact Submodule.smul_mem _ _ (multi_mem d r)
  · apply span_stable
    rintro _ ⟨_,r,rfl⟩
    exact multi_mem d (r+1)

theorem low_rotation (k M c : ℕ) (a : ℂ) :
    Rotational (pull (a • lowProjector (N:=k) (M:=M) Finset.univ c)) := by
  obtain ⟨hr,hl,_⟩ := relativeH_stable (N:=k) (M:=M) Finset.univ 0 (Finset.mem_univ _) c
  rw [← low_orthogonal_eq_relative Finset.univ 0 (Finset.mem_univ _) c] at hr hl
  apply rotation
  · simpa only [Submodule.orthogonal_orthogonal] using
      stable_orth _ _ _ (transport_raise_adjoint _) hl
  · simpa only [Submodule.orthogonal_orthogonal] using
      stable_orth _ _ _ (transport_lower_adjoint _) hr

noncomputable def localTerm (p M : ℕ) (g : ℕ → ℝ) (g6 : ℝ) (j : ℕ) : SphereOp j M :=
  if hj : j = 5 then hj.symm ▸ ((g6 : ℂ) • project (multi (sixDirection p M)))
  else (g (j+1) : ℂ) • lowProjector Finset.univ (cutoff p (j+1))

noncomputable def parentBlocks (p M : ℕ) (g : ℕ → ℝ) (g6 : ℝ) : Blocks M :=
  fun j => pull (localTerm p M g g6 j)

theorem block_rotation (p M : ℕ) (g : ℕ → ℝ) (g6 : ℝ) (j : ℕ) :
    Rotational (parentBlocks p M g g6 j) := by
  unfold parentBlocks localTerm
  split
  · subst j
    exact multi_rotation _ _
  · exact low_rotation _ _ _ _

theorem block_cutoff (p M : ℕ) (g : ℕ → ℝ) (g6 : ℝ) (ht : 15*p+3 ≤ T)
    (j : ℕ) (hj : 1 ≤ j) (hu : j+1 ≤ 6) :
    Truncated Finset.univ T (transport (parentBlocks p M g g6 j)) := by
  rw [parentBlocks,transport_pull,localTerm]
  split
  · subst j
    apply Truncated.smul
    intro x hx
    change ((multi (sixDirection p M)).orthogonalProjection x : H 5 M) =
      ((0 : multi (sixDirection p M)) : H 5 M)
    rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]
    apply Submodule.orthogonal_le (excluded_le_low (fun _ : Unit => sixDirection p M)
      (c:=T+1) (fun _ => Nat.lt_succ_of_le ht))
    exact (low_zero _ _ _).mp hx
  · apply Truncated.smul
    apply low_truncated
    unfold cutoff
    split_ifs <;> omega

end FQHEResearch.JainA05ParentBlocks
