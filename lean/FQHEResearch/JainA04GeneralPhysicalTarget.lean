import FQHEResearch.JainA04GeneralMatrices

open Matrix
namespace FQHEResearch.JainA04GeneralPhysicalTarget
open JainA04GeneralMatrices JainA04PhysicalWrapper JainAnyTargetActual JainA04Original
open JainTargetTransportActual JainElectronicRequestedWord JainPhysicalTensorProjection
open JainA04LiteralMatrices JainLocalTransfer JainProjectedCoefficient JainOrderedParticle

/-- Eq(7) exponents in the latest arbitrary-p statement, with
the author's actual flux N_phi,0 = p(2n−1)+n−2. -/
theorem paper_eq7_exponentsP (k p : ℕ) (hp : 0<p) (w : Fin (k+1)→Bool) :
    physicalExponentP p (extendWord w) (0,false)=0 ∧
    physicalExponentP p (extendWord w) (0,true)=p-1 ∧
    physicalExponentP p (extendWord w) (Fin.last (k+2),false)=
      physicalFlux (k+3) p-p+1 ∧
    physicalExponentP p (extendWord w) (Fin.last (k+2),true)=physicalFlux (k+3) p ∧
    ∀ i : Fin (k+1),
      physicalExponentP p (extendWord w) (Fin.castSucc i.succ,false)=
        ((2*p+1)*(i.val+1)-1)+(if w i then 1 else 0) ∧
      physicalExponentP p (extendWord w) (Fin.castSucc i.succ,true)=
        ((2*p+1)*(i.val+1)-1)+(if w i then p else p+1) := by
  have h0 : active (k+1) (0 : Fin (k+3))=false := by simp [active]
  have hlast : active (k+1) (Fin.last (k+2))=false := by simp [active]
  have hf : physicalFlux (k+3) p=p*(2*(k+2))+p+k+1 := by
    unfold physicalFlux
    rw [show 2*(k+3)-1=2*(k+2)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [physicalExponentP,requestedExponent,physicalWord,h0]
  · simp [physicalExponentP,requestedExponent,physicalWord,h0]
  · simp [physicalExponentP,requestedExponent,physicalWord,hlast,hf] <;> omega
  · simp [physicalExponentP,requestedExponent,physicalWord,hlast,hf] <;> omega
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
    have hb : (2*p+1)*(i.val+1)=p*(2*(i.val+1))+(i.val+1) := by ring
    constructor <;> cases hs : w i <;>
      simp [physicalExponentP,requestedExponent,physicalWord,ha,hw,hs,hb] <;> omega

theorem paper_eq7_flux_boundP (k p : ℕ) (hp : 0<p) (w : Fin (k+1)→Bool)
    (c : Fin (k+3)×Bool) :
    physicalExponentP p (extendWord w) c≤physicalFlux (k+3) p := by
  rcases c with ⟨i,b⟩
  have hi:=i.isLt
  have hf : physicalFlux (k+3) p=p*(2*(k+2))+p+k+1 := by
    unfold physicalFlux
    rw [show 2*(k+3)-1=2*(k+2)+1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  have hm := Nat.mul_le_mul_left p (show 2*i.val≤2*(k+2) by omega)
  by_cases hl : i.val=k+2
  · have hlast : active (k+1) i=false := by simp [active,hl]
    cases b <;> simp [physicalExponentP,requestedExponent,physicalWord,hlast,hf,hl] <;> omega
  · cases b <;> cases hs : physicalWord (extendWord w) i <;>
      simp [physicalExponentP,requestedExponent,hf,hs] <;> omega

def paper_eq7IndexP (k p : ℕ) (hp : 0<p) (w : Fin (k+1)→Bool)
    (c : Fin (k+3)×Bool) : Fin (physicalFlux (k+3) p+1) :=
  ⟨physicalExponentP p (extendWord w) c, by
    have he:=paper_eq7_flux_boundP k p hp w c
    omega⟩

/-- Latest physical target q=p, for EVERY positive integer p:
actual tensorCoeff divided by its actual all-R root, with no
intermediate polynomial or common global scale in the result. -/
theorem actual_target_tensor_A04P (k p : ℕ) (hp : 0<p) :
    let root := tensorCoeff (k+3) p
      (paper_eq7IndexP k p hp (fun _ : Fin (k+1)=>false))
    root≠0 ∧
    ∀ w : Fin (k+1)→Bool,
      tensorCoeff (k+3) p (paper_eq7IndexP k p hp w)/root =
      ((Matrix.dotProduct
        (Matrix.vecMul (rowVector (parameter (p:ℝ),2-parameter (p:ℝ)))
          (orderedMatrixProductP (p:ℝ) (parameter (p:ℝ)) (k+1) w))
        (endpointColumn (parameter (p:ℝ))) / (parameter (p:ℝ))^2 : ℝ) : ℂ) := by
  obtain ⟨Q,hQ,h⟩:=actual_physical_general_A04 k p p hp hp
  dsimp only at h ⊢
  have he (w : Fin (k+1)→Bool) :
      ((MvPolynomial.coeff (exponentVector (physicalExponentP p (extendWord w)))
        ((orderedVandermonde (k+3))^(p-1)*Q) : ℝ) : ℂ) =
        tensorCoeff (k+3) p (paper_eq7IndexP k p hp w) := by
    rw [← hQ]
    exact (sphereProjected_tensorCoeff (k+3) p (by omega) (paper_eq7IndexP k p hp w)).2
  have hroot : extendWord (fun _ : Fin (k+1)=>false)=(fun _ : Fin (k+3)=>false) := by
    funext i
    simp [extendWord]
  rw [← he (fun _=>false),hroot]
  refine ⟨by exact_mod_cast h.1,?_⟩
  intro w
  rw [← he w,← Complex.ofReal_div]
  exact_mod_cast h.2 w

end FQHEResearch.JainA04GeneralPhysicalTarget
