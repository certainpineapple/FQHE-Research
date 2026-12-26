import FQHEResearch.JainA02FluxDeficit
import FQHEResearch.JainA02PhysicalHilbert

open scoped BigOperators
namespace FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxDeficit
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert

noncomputable def weightAt {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (j : ℕ) : ℂ :=
  (S.card*M:ℕ)-2*(j:ℂ)

theorem weightAt_injective {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) :
    Function.Injective (weightAt M S) := by
  intro j k h
  unfold weightAt at h
  have he : (j:ℂ)=(k:ℂ):=by linear_combination (-1/2:ℂ)*h
  exact_mod_cast he

noncomputable def filterVector {N M : ℕ} (S : Finset (Fin (N+1))) :
    List ℕ→FluxSpace N M→FluxSpace N M
  | [],f=>f
  | j::rest,f=>zFlux S (filterVector S rest f)-weightAt M S j•filterVector S rest f

theorem filter_stable {N M : ℕ} (S : Finset (Fin (N+1))) (U : Submodule ℂ (FluxSpace N M))
    (hU : ∀ f∈U,zFlux S f∈U) (v : FluxSpace N M) (hv : v∈U) (js : List ℕ) :
    filterVector S js v∈U := by
  induction js with
  | nil=>exact hv
  | cons j js ih=>exact U.sub_mem (hU _ ih) (U.smul_mem (weightAt M S j) ih)

theorem filter_coeff {N M : ℕ} (S : Finset (Fin (N+1))) (v : FluxSpace N M)
    (js : List ℕ) (a : Config N M) :
    coeffVector (filterVector S js v) a=
      (js.map (fun j=>configTwiceZ S a-weightAt M S j)).prod*coeffVector v a := by
  induction js with
  | nil=>simp [filterVector]
  | cons j js ih=>
    simp only [filterVector,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zFlux_coeff,ih,List.map_cons,List.prod_cons]
    ring

/-- Every nonzero invariant subspace contains a genuine
physical Euler eigenvector. Spectral filters select one
nonzero actual coefficient sector, retaining all multiplicities. -/
theorem actualEuler_exists {N M : ℕ} (S : Finset (Fin (N+1))) (U : Submodule ℂ (FluxSpace N M))
    (hU : U≠⊥) (hZ : ∀ f∈U,zFlux S f∈U) :
    ∃ v∈U,∃ (ell : ℂ),v≠0∧zFlux S v=ell•v := by
  classical
  obtain ⟨v,hv,hvn⟩ : ∃ v∈U,v≠0 := by
    by_contra h
    push_neg at h
    apply hU
    exact le_antisymm (fun w hw=>(by simpa using (h w hw) : w∈(⊥ : Submodule ℂ (FluxSpace N M)))) bot_le
  have ha : ∃ a : Config N M,coeffVector v a≠0 := by
    by_cases he : ∃ a : Config N M, coeffVector v a≠0
    · exact he
    · exfalso
      apply hvn
      apply coeffVector_injective
      funext b
      rw [map_zero]
      change coeffVector v b=0
      by_contra hn
      exact he ⟨b,hn⟩
  obtain ⟨a,ha⟩:=ha
  let m:=configDeficit S a
  let js:=(List.range (S.card*M+1)).filter (fun j=>j≠m)
  let w:=filterVector S js v
  have hw : w∈U:=filter_stable S U hZ v hv js
  have hwa : coeffVector w a≠0 := by
    dsimp only [w]
    rw [filter_coeff]
    apply mul_ne_zero _ ha
    apply List.prod_ne_zero
    intro hz
    obtain ⟨j,hj,hzero⟩:=List.mem_map.mp hz
    have hn : j≠m:=by simpa [js] using (List.mem_filter.mp hj).2
    have hh := sub_eq_zero.mp hzero
    exact hn ((weightAt_injective M S) hh).symm
  refine ⟨w,hw,weightAt M S m,fun hn=>hwa (by rw [hn,map_zero]; rfl),?_⟩
  apply coeffVector_injective
  funext b
  simp only [zFlux_coeff,map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : configDeficit S b=m
  · change weightAt M S (configDeficit S b)*coeffVector w b=_
    rw [he]
  · have hj : configDeficit S b∈js := by
      simp [js,he,show configDeficit S b<S.card*M+1 by have h:=deficit_bound S b; omega]
    have hh : coeffVector w b=0 := by
      dsimp only [w]
      rw [filter_coeff]
      have hz : (0:ℂ)∈js.map (fun j=>configTwiceZ S b-weightAt M S j) :=
        List.mem_map.mpr ⟨configDeficit S b,hj,by change weightAt M S _-weightAt M S _=0; ring⟩
      rw [List.prod_eq_zero hz,zero_mul]
    rw [hh,mul_zero,mul_zero]

/-- The actual polynomial Lie package; each relation is the
already proved physical chart identity, not a model assumption. -/
theorem actual_flux_lie {N M : ℕ} (S : Finset (Fin (N+1))) :
    LieLadder (raiseFlux (M:=M) S) (lowerFlux S) (zFlux S) := by
  constructor
  · intro f
    apply Subtype.ext
    exact FQHEResearch.JainA02PhysicalSU2.physical_comm_RL M S f.val
  · intro f
    apply Subtype.ext
    change JainA02RelativeIdeal.clusterTwiceZ M S (JainA02RelativeIdeal.clusterRaise S f.val) -
      JainA02RelativeIdeal.clusterRaise S (JainA02RelativeIdeal.clusterTwiceZ M S f.val) =
        (2:ℂ) • JainA02RelativeIdeal.clusterRaise S f.val
    rw [Algebra.smul_def]
    exact FQHEResearch.JainA02PhysicalSU2.physical_comm_ZR M S f.val
  · intro f
    apply Subtype.ext
    change JainA02RelativeIdeal.clusterTwiceZ M S (JainA02RelativeIdeal.clusterLower M S f.val) -
      JainA02RelativeIdeal.clusterLower M S (JainA02RelativeIdeal.clusterTwiceZ M S f.val) =
        (-2:ℂ) • JainA02RelativeIdeal.clusterLower M S f.val
    simp only [Algebra.smul_def,map_neg,neg_mul]
    exact FQHEResearch.JainA02PhysicalSU2.physical_comm_ZL M S f.val

theorem transported_descent {N M : ℕ} (A : FluxSpace N M→ₗ[ℂ]FluxSpace N M)
    (r : ℕ) (f : FluxSpace N M) :
    descent (transport A) r (physicalEquiv N M f)=physicalEquiv N M (descent A r f) := by
  induction r with
  | zero=>rfl
  | succ r ih=>rw [descent,ih,transport_apply,descent]

theorem physical_euler_exists {N M : ℕ} (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M))
    (hU : U≠⊥) (hZ : Stable (transport (zFlux S)) U) :
    ∃ v∈U,∃ (ell : ℂ),v≠0∧transport (zFlux S) v=ell•v := by
  let W:=U.comap (physicalEquiv N M).toLinearMap
  have hW : W≠⊥:=by
    intro h
    apply hU
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective v
    have hf : f∈W:=hv
    rw [h,Submodule.mem_bot] at hf
    rw [hf,map_zero]
    exact Submodule.zero_mem _
  have hZW : ∀ f∈W,zFlux S f∈W:=by
    intro f hf
    change physicalEquiv N M (zFlux S f)∈U
    rw [← transport_apply]
    exact hZ _ hf
  obtain ⟨f,hf,ell,hfn,hfz⟩:=actualEuler_exists S W hW hZW
  refine ⟨physicalEquiv N M f,hf,ell,?_,?_⟩
  · exact fun h=>hfn ((physicalEquiv N M).injective (by simpa using h))
  · rw [transport_apply,hfz,map_smul]

theorem actual_physical_highest_span {N M : ℕ} (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M))
    (hR : Stable (transport (raiseFlux S)) U) (hL : Stable (transport (lowerFlux S)) U)
    (hZ : Stable (transport (zFlux S)) U) :
    HighestSpan (transport (raiseFlux S)) (transport (lowerFlux S)) (transport (zFlux S)) U=U := by
  apply unitary_highest_span_eq _ _ _ (transport_lie _ _ _ (actual_flux_lie S)) U hR hL hZ
    (transport_raise_adjoint S) (transport_lower_adjoint S) (transport_z_adjoint S)
    (physical_euler_exists S)
  intro v
  obtain ⟨f,rfl⟩:=(physicalEquiv N M).surjective v
  refine ⟨S.card*M+1,?_⟩
  rw [transported_descent,actual_raising_nilpotent,map_zero]

end FQHEResearch.JainA02FluxEigen
