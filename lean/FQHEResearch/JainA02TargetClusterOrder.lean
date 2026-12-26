import FQHEResearch.JainA02NativeClusterOrder
import FQHEResearch.JainA02DeltaRelativeMinimum
import FQHEResearch.JainA02ActualCurve

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainVandermondeExpansion
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainUnshiftedProjected

/-- Exact physical ordered Vandermonde after the same complex
particle equivalence is literally Delta in the full-space proof. -/
theorem actual_Delta_transport (t : ℕ) :
    particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (orderedVandermonde (t+1)))=
      Delta (2*t+1) := by
  have he : MvPolynomial.map Complex.ofRealHom (orderedVandermonde (t+1))=
      orderedVanderR (R:=ℂ) (t+1) := by
    unfold orderedVandermonde orderedVanderR
    simp only [map_prod,map_sub,MvPolynomial.map_X]
  rw [he,orderedVander_det,Delta_det]
  change (particleComplexEquiv t).toAlgHom.toRingHom
    (Matrix.vandermonde (fun i : Fin (2*t+1+1)=>(X (particleAt (n:=t+1) i):JainActualPartial.CPoly (t+1)))).det = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change particleComplexEquiv t ((X (particleAt (n:=t+1) i):JainActualPartial.CPoly (t+1))^j.val)=(X i:P (2*t+1))^j.val
  rw [map_pow]
  congr 1
  simp [particleComplexEquiv,MvPolynomial.renameEquiv_apply,particleEquiv,particleIndex_at] <;>
    exact particleIndex_at (n:=t+1) i

theorem native_residual_transport (k q : ℕ) :
    particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)))=
      Delta (2*(k+2)+1)^(q-1)*
        particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q)) := by
  rw [nativeResidual_spec,map_mul,map_pow,map_mul,map_pow,actual_Delta_transport]

/-- True Delta has at least its exact internal pair order;
multiply any physical factor without losing that order. -/
theorem Delta_pow_relative_order {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S) (p : ℕ) :
    Delta N^p∈relativeIdeal o S (p*S.card.choose 2) := by
  obtain ⟨L,hL,hn⟩:=Delta_cluster_min S o ho
  rw [relative_order_iff,order_iff_scale_dvd,map_pow,map_pow,hL,mul_pow,← pow_mul,Nat.mul_comm]
  exact dvd_mul_right _ _

theorem relative_mul {N : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (a b : ℕ) (F G : P N)
    (hf : F∈relativeIdeal o S a) (hg : G∈relativeIdeal o S b) :
    F*G∈relativeIdeal o S (a+b) := by
  rw [relative_order_iff] at hf hg ⊢
  rw [map_mul]
  exact order_mul _ _ _ _ _ hf hg

theorem cut_remultiply (q p k : ℕ) (hq : 0<q) (hp : 0<p) (hk : 2≤k) (hk' : k≤6) :
    (p-1)*k.choose 2+(physicalCut q k-(q-1)*k.choose 2)=physicalCut p k := by
  interval_cases k <;> norm_num [physicalCut,Nat.choose] <;> omega

/-- Actual q-electronic relative order cancellation removes
exactly Δ^(q−1), then literal target Δ^(p−1) restores original
p-dependent threshold for all actual 2..6 clusters. -/
theorem actual_target_cluster (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (S : Finset (Fin (2*(k+2)+1+1))) (o : Fin (2*(k+2)+1+1))
    (ho : o∈S) (hk : 2≤S.card) (hk' : S.card≤6) :
    particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      ((orderedVandermonde (k+3))^(p-1)*nativeResidual k q))∈relativeIdeal o S (physicalCut p S.card) := by
  let F:=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)))
  let Q:=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q))
  have hF : F=Delta (2*(k+2)+1)^(q-1)*Q:=native_residual_transport k q
  have hO : F∈relativeIdeal o S (physicalCut q S.card):=actual_native_cluster hq _ S o ho hk hk'
  have hQ:=quotient_relative_order S o ho F Q hF hO
  have hD:=Delta_pow_relative_order S o ho (p-1)
  have h:=relative_mul S o _ _ _ _ hD hQ
  rw [cut_remultiply q p S.card hq hp hk hk'] at h
  rw [map_mul,map_pow,map_mul,map_pow,actual_Delta_transport]
  exact h

theorem hatState_cluster (k p q : ℕ) (hp : 0<p)
    (S : Finset (Fin (2*(k+2)+1+1))) (o : Fin (2*(k+2)+1+1))
    (ho : o∈S) (hk : 2≤S.card) (hk' : S.card≤6) :
    particleComplexEquiv (k+2) (hatState k p q)∈relativeIdeal o S (physicalCut p S.card) := by
  unfold hatState
  rw [map_smul]
  rw [Algebra.smul_def]
  change C _ * particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
    ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)))∈relativeIdeal o S (physicalCut p S.card)
  exact Ideal.mul_mem_left _ _ (actual_target_cluster k p (q+1) hp (by omega) S o ho hk hk')

end FQHEResearch.JainA02TargetClusterOrder
