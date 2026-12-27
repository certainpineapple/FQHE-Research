import FQHEResearch.JainA02PhysicalH0

/-! Paper I, §8. A common angular cutoff on the full finite sphere.
Only an input cutoff is needed for the vanishing theorems below. It
allows arbitrary matrices on all multiplicities and arbitrary signs. -/

namespace FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02AngularProjector

variable {N M T : ℕ}

abbrev ParticleSet (N : ℕ) := Finset (Fin (N+1))
abbrev SphereOp (N M : ℕ) := H N M →ₗ[ℂ] H N M

/-- No action on channels m > T. Here lowProjector uses a strict bound. -/
def Truncated (S : ParticleSet N) (T : ℕ) (A : SphereOp N M) : Prop :=
  ∀ x, lowProjector S (T+1) x = 0 → A x = 0

theorem low_zero (S : ParticleSet N) (c : ℕ) (x : H N M) :
    lowProjector S c x = 0 ↔ x ∈ (lowRelativeSpan S c)ᗮ := by
  change ((lowRelativeSpan S c).orthogonalProjection x : H N M) =
    ((0 : lowRelativeSpan (M:=M) S c) : H N M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff]

theorem truncated_iff (S : ParticleSet N) (T : ℕ) (A : SphereOp N M) :
    Truncated S T A ↔ A.comp (lowProjector S (T+1)) = A := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    have he := h (x - lowProjector S (T+1) x)
      ((low_zero S (T+1) _).mpr ((lowRelativeSpan S (T+1)).sub_orthogonalProjection_mem_orthogonal x))
    rw [map_sub,sub_eq_zero] at he
    exact he.symm
  · intro h x hx
    have he := LinearMap.congr_fun h x
    rw [LinearMap.comp_apply,hx,map_zero] at he
    exact he.symm

theorem low_mono (S : ParticleSet N) {a b : ℕ} (hab : a ≤ b) :
    lowRelativeSpan (M:=M) S a ≤ lowRelativeSpan S b := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,m,r,hm,hR,hZ,rfl⟩
  exact Submodule.subset_span ⟨f,m,r,hm.trans_le hab,hR,hZ,rfl⟩

theorem low_zero_mono (S : ParticleSet N) {a b : ℕ} (hab : a ≤ b) (x : H N M)
    (hx : lowProjector S b x = 0) : lowProjector S a x = 0 := by
  rw [low_zero] at hx ⊢
  exact Submodule.orthogonal_le (low_mono S hab) hx

theorem Truncated.mono {S : ParticleSet N} {A : SphereOp N M} {U : ℕ}
    (h : Truncated S T A) (htu : T ≤ U) : Truncated S U A :=
  fun x hx => h x (low_zero_mono S (Nat.succ_le_succ htu) x hx)

theorem Truncated.smul {S : ParticleSet N} {A : SphereOp N M}
    (h : Truncated S T A) (c : ℂ) : Truncated S T (c • A) := by
  intro x hx
  rw [LinearMap.smul_apply,h x hx,smul_zero]

theorem low_truncated (S : ParticleSet N) (c : ℕ) (hc : c ≤ T+1) :
    Truncated S T (lowProjector (M:=M) S c) := low_zero_mono S hc

end FQHEResearch.JainA05Cutoff
