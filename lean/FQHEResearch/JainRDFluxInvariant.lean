import FQHEResearch.JainAnyTargetActual

open scoped BigOperators
namespace FQHEResearch.JainRDFluxInvariant
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicNativeTransfer
open FQHEResearch.JainElectronicChoiceChain
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainPrefixLeading

/-- Local coefficients implementing actual R or D=S+(p+1)R.
Inactive endpoints are fixed to the residual R flag false. -/
noncomputable def rdMix {n : ℕ} (p : ℕ) (active w : Fin n→Bool)
    (i : Fin n) (b : Bool) : ℝ :=
  if active i then
    if w i then (if b then 1 else (p:ℝ)+1)
    else (if b then 0 else 1)
  else (if b then 0 else 1)

noncomputable def rdTransform {n : ℕ} (p : ℕ) (active w : Fin n→Bool)
    (F : (Fin n→Bool)→ℝ) : ℝ :=
  ∑ s : Fin n→Bool,(∏ i,rdMix p active w i (s i))*F s

/-- The actual local D weight is independent of p because
(q−1)−(p−1)+(p+1)=q+1. -/
noncomputable def rdInvariantWeight {n : ℕ} (q : ℕ) (active w : Fin n→Bool)
    (i : Fin n) (a : LocalChoice q) : ℝ :=
  if active i then
    if w i then signedLocalWeight q true a+((q:ℝ)+1)*signedLocalWeight q false a
    else signedLocalWeight q false a
  else signedLocalWeight q true a

theorem rd_local_sum {n p q : ℕ} (hp : 0<p) (hq : 0<q)
    (active w : Fin n→Bool) (i : Fin n) (a : LocalChoice q) :
    (∑ b : Bool,rdMix p active w i b*
      mixedWeight q active (fun _=>p-1) (fun _=>b) i a)=
      rdInvariantWeight q active w i a := by
  rw [Fintype.sum_bool]
  cases ha : active i <;> cases hw : w i <;>
    simp [rdMix,mixedWeight,rdInvariantWeight,ha,hw,
      Nat.cast_sub (show 1≤p from hp),Nat.cast_sub (show 1≤q from hq)] <;> ring

/-- Finite exact expansion over every R/S choice gives one
independent local R/D weight per site. The chain interactions H
are untouched. No factorization of H is required or assumed. -/
theorem rd_transform_model {n p q : ℕ} (hp : 0<p) (hq : 0<q)
    (active w : Fin n→Bool) (H : (Fin n→LocalChoice q)→ℝ) :
    rdTransform p active w (mixedModel q active H (fun _=>p-1)) =
      weightedSum (rdInvariantWeight q active w) H := by
  classical
  calc
    _ = ∑ s : Fin n→Bool,∑ a : Fin n→LocalChoice q,
      ((∏ i,rdMix p active w i (s i))*
        (∏ i,mixedWeight q active (fun _=>p-1) s i (a i)))*H a := by
      unfold rdTransform mixedModel weightedSum
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ a : Fin n→LocalChoice q,∑ s : Fin n→Bool,
      ((∏ i,rdMix p active w i (s i))*
        (∏ i,mixedWeight q active (fun _=>p-1) s i (a i)))*H a :=
      Finset.sum_comm
    _ = _ := by
      unfold weightedSum
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_mul]
      congr 1
      calc
        _ = ∑ s : Fin n→Bool,∏ i,
          rdMix p active w i (s i)*
            mixedWeight q active (fun _=>p-1) (fun _=>s i) i (a i) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [← Finset.prod_mul_distrib]
          rfl
        _ = ∏ i, ∑ b : Bool,rdMix p active w i b*
          mixedWeight q active (fun _=>p-1) (fun _=>b) i (a i) := by
          exact (Fintype.prod_sum (fun i b=>rdMix p active w i b*
            mixedWeight q active (fun _=>p-1) (fun _=>b) i (a i))).symm
        _ = _ := by
          apply Finset.prod_congr rfl
          intro i _
          exact rd_local_sum hp hq active w i (a i)

/-- Invalid endpoint flags contribute exactly zero to R/D
expansion, hence actual coefficient theorem applies termwise. -/
theorem rd_invalid_zero {n : ℕ} (p : ℕ) (active w s : Fin n→Bool)
    (hs : ¬ validWord active s) :
    (∏ i,rdMix p active w i (s i))=0 := by
  classical
  unfold validWord at hs
  push_neg at hs
  obtain ⟨i,ha,hb⟩ := hs
  have hsi : s i=true := by cases h : s i <;> simp_all
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [rdMix,ha,hsi])

/-- The original actual R/D coefficient (linear combinations of
literal ordinary Eq7 monomials) after arbitrary positive p
remultiplication, with no input from hypothetical wavefunctions. -/
noncomputable def actualRDCoeff (k p : ℕ) (P : Poly (k+2))
    (w : Fin (k+2)→Bool) : ℝ :=
  rdTransform p (active k) w
    (fun s=>MvPolynomial.coeff (exponentVector (physicalExponentP p s)) P)

theorem actual_RD_root_scaled (k p q : ℕ) (hp : 0<p) (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (w : Fin (k+3)→Bool) :
    actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q0) w=
      commonFactor (k+1) q*
        weightedSum (rdInvariantWeight q (active (k+1)) w) (chainKernel (k+1) q) := by
  have he :
      actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q0) w =
        commonFactor (k+1) q*
          rdTransform p (active (k+1)) w
            (mixedModel q (active (k+1)) (chainKernel (k+1) q) (fun _=>p-1)) := by
    unfold actualRDCoeff rdTransform
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : validWord (active (k+1)) s
    · dsimp only
      rw [actual_mixed_of_quotient k p q hp hq Q0 hQ0 s hs]
      ring
    · rw [rd_invalid_zero p (active (k+1)) w s hs]
      simp
  rw [he,rd_transform_model hp hq]

/-- Literal original R/D physical coefficients are invariant
under arbitrary target p≥1 after the common Vandermonde quotient
is fixed. In particular the accepted p=2 transfer can be reused. -/
theorem actual_RD_flux_invariant (k p p' q : ℕ) (hp : 0<p) (hp' : 0<p') (hq : 0<q)
    (Q0 : Poly (k+3))
    (hQ0 : unshiftedProjectedPolynomial (k+3) q (physicalM (k+3) q)=
      (orderedVandermonde (k+3))^(q-1)*Q0)
    (w : Fin (k+3)→Bool) :
    actualRDCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*Q0) w=
      actualRDCoeff (k+1) p' ((orderedVandermonde (k+3))^(p'-1)*Q0) w := by
  rw [actual_RD_root_scaled k p q hp hq Q0 hQ0,
    actual_RD_root_scaled k p' q hp' hq Q0 hQ0]

end FQHEResearch.JainRDFluxInvariant
