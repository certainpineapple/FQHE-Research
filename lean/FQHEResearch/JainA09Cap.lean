import FQHEResearch.JainA09Ladder

/-! Paper I, §27. The cap on a leading jet follows from the
last occupied weight of each exact physical multiplet. -/

open MvPolynomial
namespace FQHEResearch.JainA09Cap
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA09Ladder

variable {N M m r : ℕ} {S : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem weight_euler {v : FluxSpace N M} (hZ : zFlux S v = weightAt M S m • v) :
    vectorField S 1 v.val = C (m:ℂ)*v.val := by
  apply angular_euler_deficit M
  have h := congrArg (fun f : FluxSpace N M => f.val) hZ
  change clusterTwiceZ M S v.val = weightAt M S m • v.val at h
  rw [Algebra.smul_def] at h
  exact h

theorem split_degree (ho : o ∈ S) (d : Fin (N+1) →₀ ℕ) :
    subsetDegree S d = d o + subsetDegree (S.erase o) d :=
  (Finset.add_sum_erase S (fun i => d i) ho).symm

theorem centered_weight (ho : o ∈ S) {v : FluxSpace N M}
    (hZ : zFlux S v = weightAt M S m • v) (d : Fin (N+1) →₀ ℕ)
    (hd : coeff d (centerMap S o v.val) ≠ 0) :
    subsetDegree S d = m := by
  apply euler_eigen_degree S m _ _ d hd
  rw [center_euler S o ho,weight_euler hZ,map_mul,center_C]

/-- Every surviving local monomial after centering has degree
at most |S|M−r if the diagonal ideal order is at least r. -/
theorem relative_upper (ho : o ∈ S) (f : FluxSpace N M)
    (hf : f.val ∈ relativeIdeal o S r) (d : Fin (N+1) →₀ ℕ)
    (hd : coeff d (centerMap S o f.val) ≠ 0) : subsetDegree S d + r ≤ S.card*M := by
  by_contra h
  have hx := (relativeH_mem S o r f).mpr hf
  rw [relative_equals_highest_sectors S o ho] at hx
  let E := (physicalEquiv N M).symm
  have aux (x : H N M) (hmem : x ∈ highRelativeSpan S r) :
      coeff d (centerMap S o (E x).val) = 0 := by
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v,m,a,hm,hR,hZ,rfl⟩ := hw
      simp only [E,LinearEquiv.symm_apply_apply]
      by_contra hn
      have he := centered_weight ho (descendant_flux_weight S v m a hZ) d hn
      have hne : descent (lowerFlux S) a v ≠ 0 := by
        intro hz
        rw [hz] at hn
        exact hn (by simp)
      have hv : v ≠ 0 := by
        rintro rfl
        apply hne
        suffices ∀ j, descent (lowerFlux (M:=M) S) j 0 = 0 from this a
        intro j
        induction j with
        | zero => rfl
        | succ a ih => rw [descent,ih,map_zero]
      have := (ladder_nonzero hv hR hZ).mp hne
      omega
    | zero => simp
    | add x y _ _ h1 h2 => simp only [map_add,Submodule.coe_add,coeff_add,h1,h2,add_zero]
    | smul a x _ ih =>
      rw [map_smul,Submodule.coe_smul_of_tower,Algebra.smul_def]
      change coeff d (centerMap S o (C a * (E x).val)) = 0
      rw [map_mul,center_C,coeff_C_mul,ih,mul_zero]
  apply hd
  simpa only [E,LinearEquiv.symm_apply_apply] using aux _ hx

/-- In particular, the first possible transverse degree r
has at most |S|M−2r powers of the common center. -/
theorem center_cap (ho : o ∈ S) (f : FluxSpace N M) (hf : f.val ∈ relativeIdeal o S r)
    (d : Fin (N+1) →₀ ℕ) (hd : coeff d (centerMap S o f.val) ≠ 0)
    (hr : subsetDegree (S.erase o) d = r) : d o + 2*r ≤ S.card*M := by
  have h := relative_upper ho f hf d hd
  rw [split_degree ho,hr] at h
  omega

end FQHEResearch.JainA09Cap
