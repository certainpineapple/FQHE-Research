import FQHEResearch.JainA04OriginalDirect
import FQHEResearch.JainA04LiteralDPhysical
import FQHEResearch.JainPhysicalTensorProjection

open Matrix
open scoped BigOperators
namespace FQHEResearch.JainA04PhysicalWrapper
open JainA04Original JainA04ActualTarget JainA04LiteralMatrices
open JainTargetTransportActual JainElectronicRequestedWord
open JainElectronicGlobalChain JainLocalTransfer JainPrefixLeading
open JainProjectedCoefficient JainUnshiftedProjected JainOrderedParticle
open JainPhysicalTensorProjection

/-- Eq(7), p=2, literally in the paper's adjacent-pair coordinates:
first and final endpoints, and all R/S interior pairs j=i+1.
No shifted exponents or occupation/Fock weights occur here. -/
theorem paper_eq7_exponents (k : ℕ) (w : Fin (k+1)→Bool) :
    physicalExponent (extendWord w) (0,false)=0 ∧
    physicalExponent (extendWord w) (0,true)=1 ∧
    physicalExponent (extendWord w) (Fin.last (k+2),false)=5*(k+3)-5 ∧
    physicalExponent (extendWord w) (Fin.last (k+2),true)=5*(k+3)-4 ∧
    ∀ i : Fin (k+1),
      physicalExponent (extendWord w) (Fin.castSucc i.succ,false)=
        (5*(i.val+1)-1)+(if w i then 1 else 0) ∧
      physicalExponent (extendWord w) (Fin.castSucc i.succ,true)=
        (5*(i.val+1)-1)+(if w i then 2 else 3) := by
  have h0 : active (k+1) (0 : Fin (k+3))=false := by simp [active]
  have hlast : active (k+1) (Fin.last (k+2))=false := by simp [active]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [physicalExponent,requestedExponent,physicalWord,h0]
  · simp [physicalExponent,requestedExponent,physicalWord,h0]
  · simp [physicalExponent,requestedExponent,physicalWord,hlast] <;> omega
  · simp [physicalExponent,requestedExponent,physicalWord,hlast] <;> omega
  · intro i
    have h : 0 < (Fin.castSucc i.succ : Fin (k+3)).val ∧
        (Fin.castSucc i.succ : Fin (k+3)).val < k+2 := by
      change 0 < i.val+1 ∧ i.val+1 < k+2
      omega
    have ha : active (k+1) (Fin.castSucc i.succ)=true := by simp [active,h]
    have hw : extendWord w (Fin.castSucc i.succ)=w i := by
      unfold extendWord
      rw [dif_pos h]
      congr 1
    constructor <;> cases hb : w i <;>
      simp [physicalExponent,requestedExponent,physicalWord,ha,hw,hb] <;> omega

/-- The actual sphere tensor coefficient has exactly the common
normalization (M_q+2)^(-2n) relative to the already accepted
ordinary unshifted polynomial. Define the normalized coefficient
polynomial over R; its physical coefficients in C are given by
the actual tensor integrals below. -/
noncomputable def sphereScale (n q : ℕ) : ℝ :=
    ((physicalFlux n q : ℝ)+2)^(2*n)

theorem sphereScale_ne (n q : ℕ) : sphereScale n q≠0 := by
  unfold sphereScale
  positivity

noncomputable def sphereProjected (n q : ℕ) : Poly n :=
    MvPolynomial.C (sphereScale n q)⁻¹ *
      unshiftedProjectedPolynomial n q (physicalM n q)

theorem sphereProjected_tensorCoeff (n q : ℕ) (hn : 2≤n)
    (m : Fin n × Bool → Fin (physicalFlux n q+1)) :
    (MvPolynomial.coeff (exponentVector (fun i=>(m i).val))
        (sphereProjected n q) : ℝ) = (tensorCoeff n q m).re ∧
    ((MvPolynomial.coeff (exponentVector (fun i=>(m i).val))
        (sphereProjected n q) : ℝ) : ℂ)=tensorCoeff n q m := by
  have h := actual_tensor_coefficient n q hn m
  have ha : ((sphereScale n q : ℝ) : ℂ)≠0 :=
    by exact_mod_cast sphereScale_ne n q
  have he : ((MvPolynomial.coeff (exponentVector (fun i=>(m i).val))
        (sphereProjected n q) : ℝ) : ℂ)=tensorCoeff n q m := by
    unfold sphereProjected
    rw [MvPolynomial.coeff_C_mul,Complex.ofReal_mul,Complex.ofReal_inv]
    change ((sphereScale n q : ℝ) : ℂ)⁻¹ *
      ((MvPolynomial.coeff (exponentVector (fun i=>(m i).val))
        (unshiftedProjectedPolynomial n q (physicalM n q)) : ℝ) : ℂ)=_
    apply (mul_left_cancel₀ ha)
    rw [← mul_assoc,mul_inv_cancel₀ ha,one_mul]
    simpa only [sphereScale,Complex.ofReal_pow] using h.symm
  exact ⟨by simpa using congrArg Complex.re he,he⟩

/-- Latest A04: n=k+3≥3; for every auxiliary projected q≥1,
the original orthogonally projected sphere coefficient polynomial
has common factor Δ^(q−1). After remultiplying by one Δ (p=2)
one single nonzero all-R ordinary root coefficient normalizes
every Eq(7) R/S word. The matrix product is literal. This does
not assert any MPS formula outside that set of words. -/
theorem actual_physical_A04 (k q : ℕ) (hq : 0<q) :
    ∃ Q : Poly (k+3),
      sphereProjected (k+3) q=(orderedVandermonde (k+3))^(q-1)*Q ∧
      let Y := orderedVandermonde (k+3)*Q
      let root := MvPolynomial.coeff
        (exponentVector (physicalExponent (extendWord (fun _ : Fin (k+1)=>false)))) Y
      root ≠ 0 ∧
      ∀ w : Fin (k+1)→Bool,
        MvPolynomial.coeff (exponentVector (physicalExponent (extendWord w))) Y / root =
        Matrix.dotProduct
          (Matrix.vecMul (rowVector (parameter (q:ℝ),2-parameter (q:ℝ)))
            (orderedMatrixProduct (parameter (q:ℝ)) (k+1) w))
          (endpointColumn (parameter (q:ℝ))) / (parameter (q:ℝ))^2 := by
  obtain ⟨Q0,hQ0,h⟩ := actual_original_A04 k q hq
  let c : ℝ := (sphereScale (k+3) q)⁻¹
  have hc : c≠0 := inv_ne_zero (sphereScale_ne _ _)
  let Q : Poly (k+3) := MvPolynomial.C c*Q0
  refine ⟨Q,?_,?_⟩
  · unfold sphereProjected Q c
    rw [hQ0]
    ring
  · dsimp only at h ⊢
    have hy : orderedVandermonde (k+3)*Q=
        MvPolynomial.C c*(orderedVandermonde (k+3)*Q0) := by
      unfold Q
      ring
    rw [hy]
    simp only [MvPolynomial.coeff_C_mul]
    refine ⟨mul_ne_zero hc h.1,?_⟩
    intro w
    convert h.2 w using 1 <;> field_simp [hc,h.1] <;> ring

/-- Every literal Eq(7) exponent belongs to the actual q=p=2
electron flux; in particular the final S-type pair is essential. -/
theorem paper_eq7_flux_bound (k : ℕ) (w : Fin (k+1)→Bool)
    (c : Fin (k+3)×Bool) :
    physicalExponent (extendWord w) c≤physicalFlux (k+3) 2 := by
  rcases c with ⟨i,b⟩
  have hi:=i.isLt
  by_cases hl : i.val=k+2
  · have hlast : active (k+1) i=false := by simp [active,hl]
    cases b <;> simp [physicalExponent,requestedExponent,physicalWord,hlast,
      physicalFlux,hl] <;> omega
  · cases b <;> cases hs : physicalWord (extendWord w) i <;>
      simp [physicalExponent,requestedExponent,physicalFlux,hs] <;> omega

def paper_eq7Index (k : ℕ) (w : Fin (k+1)→Bool)
    (c : Fin (k+3)×Bool) : Fin (physicalFlux (k+3) 2+1) :=
  ⟨physicalExponent (extendWord w) c, by
    have he := paper_eq7_flux_bound k w c
    omega⟩

/-- On the target q=p=2 itself no artificial rescaling or
polynomial division remains: the root and each selected coefficient
are the actual sphere tensor projection coefficients. -/
theorem actual_target_tensor_A04 (k : ℕ) :
    let root := tensorCoeff (k+3) 2
      (paper_eq7Index k (fun _ : Fin (k+1)=>false))
    root≠0 ∧
    ∀ w : Fin (k+1)→Bool,
      tensorCoeff (k+3) 2 (paper_eq7Index k w)/root =
      ((Matrix.dotProduct
        (Matrix.vecMul (rowVector (parameter (2:ℝ),2-parameter (2:ℝ)))
          (orderedMatrixProduct (parameter (2:ℝ)) (k+1) w))
        (endpointColumn (parameter (2:ℝ))) / (parameter (2:ℝ))^2 : ℝ) : ℂ) := by
  obtain ⟨Q,hQ,h⟩:=actual_physical_A04 k 2 (by decide)
  simp only [show (2:ℕ)-1=1 by decide,pow_one] at hQ
  dsimp only at h ⊢
  have he (w : Fin (k+1)→Bool) :
      ((MvPolynomial.coeff (exponentVector (physicalExponent (extendWord w)))
        (orderedVandermonde (k+3)*Q) : ℝ) : ℂ) =
        tensorCoeff (k+3) 2 (paper_eq7Index k w) := by
    rw [← hQ]
    exact (sphereProjected_tensorCoeff (k+3) 2 (by omega) (paper_eq7Index k w)).2
  rw [← he (fun _=>false)]
  refine ⟨by exact_mod_cast h.1,?_⟩
  intro w
  rw [← he w,← Complex.ofReal_div]
  exact_mod_cast h.2 w

open JainA04LiteralD JainA04LiteralDPhysical
/-- Eq(8) is the same physical weighted D-segment as the literal
matrix contraction, at every positive integer auxiliary q.
The zero/one endpoint normalization is precisely that of A04. -/
theorem actual_physical_Eq8 (q : ℕ) (hq : 0<q) (l : ℕ) :
    Matrix.dotProduct (Matrix.vecMul e (MD (parameter q)^(l+1))) e =
      dSegment q l 1 1 ∧
    Matrix.dotProduct (Matrix.vecMul (rowVector (parameter q,2-parameter q))
      (MD (parameter q)^(l+1))) e / parameter q =
      dSegment q l (2/parameter q) 1 ∧
    Matrix.dotProduct (Matrix.vecMul e (MD (parameter q)^(l+1)))
      (endpointColumn (parameter q)) / parameter q =
      dSegment q l 1 (2/parameter q) ∧
    Matrix.dotProduct (Matrix.vecMul (rowVector (parameter q,2-parameter q))
      (MD (parameter q)^(l+1))) (endpointColumn (parameter q)) / parameter q^2 =
      dSegment q l (2/parameter q) (2/parameter q) := by
  have hq0 : (q:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hx : parameter (q:ℝ)≠0 := by
    unfold parameter
    positivity
  exact literal_D_agrees_Eq8 q hq0 hx l

end FQHEResearch.JainA04PhysicalWrapper
