import FQHEResearch.PairedH03Inclusion
import FQHEResearch.PairedH03Restriction

/-! A lower bound inside the literal sum of the (R.17) color spaces. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

variable {N j R : ℕ}

theorem finite_disk (N D : ℕ) (t : ℂ) : Module.Finite ℂ (disk N D t) := by
  let g : Fin (N+1) → P N := X
  have he (p : P N) : aeval g p = p := by
    have h : aeval (R:=ℂ) g = AlgHom.id ℂ (P N) := by ext; simp [g]
    rw [h]; rfl
  have hi : Function.Injective (aeval (R:=ℂ) g) := fun x y h => by rwa [he,he] at h
  have ht := coordinate_dimension (w:=fun _ => 1) (fun _ => Nat.zero_lt_one)
    (fun i => isHomogeneous_X ℂ i) hi (homogeneousSubmodule (Fin (N+1)) ℂ D) D
    (fun p => ⟨fun hp => ⟨hp,p,he p⟩,fun h => h.1⟩)
  letI := ht.1
  have hs : disk N D t ≤ homogeneousSubmodule (Fin (N+1)) ℂ D := fun _ h => h.1
  exact Module.Finite.of_injective (Submodule.inclusion hs) (Submodule.inclusion_injective hs)

def pairedSpace (N j : ℕ) : Submodule ℂ (P N) :=
  Submodule.span ℂ {p | ∃ a c n : ℕ, a+c = N+1 ∧ a ≤ c ∧
    6*a.choose 2 + 2*c.choose 2 + n = blockDegree (N+1) j ∧
    ∃ q ∈ pairSpace a c n, p = average N q}

theorem paired_le_disk :
    pairedSpace N j ≤ disk N (blockDegree (N+1) j) critical := by
  apply Submodule.span_le.mpr
  rintro p ⟨a,c,n,_,_,he,q,hq,rfl⟩
  rw [← he]
  exact average_in_disk hq.1

theorem paired_lower (hm : Large (N+1) R) (hj : j ≤ R) :
    count true (N+1) j ≤ Module.finrank ℂ (pairedSpace N j) := by
  letI := finite_disk N (blockDegree (N+1) j) critical
  letI : Module.Finite ℂ (pairedSpace N j) :=
    Module.Finite.of_injective (Submodule.inclusion paired_le_disk)
      (Submodule.inclusion_injective paired_le_disk)
  apply paired_sum
  intro d hd
  have h := allowed hm hj hd
  refine ⟨h,fun q hq => Submodule.subset_span ?_⟩
  exact ⟨_,_,_,h.size, Nat.le.intro h.rest,h.degree_eq,q,hq,rfl⟩

theorem critical_lower (p : ℕ) (hm : Large (N+1) R) (hj : j ≤ R) :
    count true (N+1) j ≤ Module.finrank ℂ (electron N p (blockDegree (N+1) j) critical) := by
  rw [electron_dim]
  letI := finite_disk N (blockDegree (N+1) j) critical
  exact (paired_lower hm hj).trans (Submodule.finrank_mono paired_le_disk)

end FQHEResearch.PairedH03
