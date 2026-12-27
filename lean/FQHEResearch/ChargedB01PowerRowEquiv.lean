import FQHEResearch.ChargedB01PowerBasis
import FQHEResearch.ChargedOriginalRowSpaceBridge

namespace FQHEResearch
open Polynomial

noncomputable def chargedPowerRowCoordinates (m : ℕ) (P κ c₀ : ℂ)
    (hκ : κ=P-c₀*((m+2:ℕ):ℂ)) :
    (Fin 2 × Fin (m+2)→ℂ)→ₗ[ℂ]chargedOriginalRowSpace m P where
  toFun x :=
    let F := chargedCoefficientPolynomial (fun i=>x (0,i))
    let G := chargedCoefficientPolynomial (fun i=>x (1,i))
    ⟨(chargedPowerRowA κ c₀ F G,chargedPhysicalRowB F G),
      chargedPowerRow_fg_inverse_bound (m+1) P κ c₀ F G (by simpa [Nat.add_assoc] using hκ)
        (chargedCoefficientPolynomial_bound (by omega) _)
        (chargedCoefficientPolynomial_bound (by omega) _)⟩
  map_add' x y := by
    let F := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (0,i))
    let G := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (1,i))
    have hF : F (x+y)=F x+F y :=
      chargedCoefficientPolynomial_add (fun i=>x (0,i)) (fun i=>y (0,i))
    have hG : G (x+y)=G x+G y :=
      chargedCoefficientPolynomial_add (fun i=>x (1,i)) (fun i=>y (1,i))
    apply Subtype.ext
    change (chargedPowerRowA κ c₀ (F (x+y)) (G (x+y)),
      chargedPhysicalRowB (F (x+y)) (G (x+y))) =
      (chargedPowerRowA κ c₀ (F x) (G x)+chargedPowerRowA κ c₀ (F y) (G y),
      chargedPhysicalRowB (F x) (G x)+chargedPhysicalRowB (F y) (G y))
    rw [hF,hG]
    apply Prod.ext <;> simp only [chargedPowerRowA,chargedPhysicalRowB,mul_add,
      derivative_add,derivative_sub] <;> ring
  map_smul' c x := by
    let F := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (0,i))
    let G := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (1,i))
    have hF : F (c • x)=C c*F x :=
      chargedCoefficientPolynomial_smul c (fun i=>x (0,i))
    have hG : G (c • x)=C c*G x :=
      chargedCoefficientPolynomial_smul c (fun i=>x (1,i))
    apply Subtype.ext
    change (chargedPowerRowA κ c₀ (F (c • x)) (G (c • x)),
      chargedPhysicalRowB (F (c • x)) (G (c • x))) =
      (c • chargedPowerRowA κ c₀ (F x) (G x),c • chargedPhysicalRowB (F x) (G x))
    rw [hF,hG]
    apply Prod.ext <;> simp only [Algebra.smul_def,Polynomial.algebraMap_eq,
      chargedPowerRowA,chargedPhysicalRowB,derivative_sub,derivative_C_mul,
      derivative_mul,derivative_C,zero_mul,zero_add] <;> ring

theorem chargedPowerRowCoordinates_bijective (m : ℕ) (P κ c₀ : ℂ)
    (hκ : κ=P-c₀*((m+2:ℕ):ℂ)) (hκ0 : κ≠0) :
    Function.Bijective (chargedPowerRowCoordinates m P κ c₀ hκ) := by
  classical
  constructor
  · intro x y hxy
    let F := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (0,i))
    let G := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (1,i))
    have hA : chargedPowerRowA κ c₀ (F x) (G x)=chargedPowerRowA κ c₀ (F y) (G y) :=
      congrArg (fun z : chargedOriginalRowSpace m P=>z.val.1) hxy
    have hB : chargedPhysicalRowB (F x) (G x)=chargedPhysicalRowB (F y) (G y) :=
      congrArg (fun z : chargedOriginalRowSpace m P=>z.val.2) hxy
    have hx := chargedPowerRow_fg_inverse_forward (F x) (G x) κ c₀ hκ0
    have hy := chargedPowerRow_fg_inverse_forward (F y) (G y) κ c₀ hκ0
    have hxF : C κ⁻¹*(chargedPowerRowA κ c₀ (F x) (G x)+
        C c₀*(chargedPhysicalRowB (F x) (G x)).derivative)=F x := hx.1
    have hyF : C κ⁻¹*(chargedPowerRowA κ c₀ (F y) (G y)+
        C c₀*(chargedPhysicalRowB (F y) (G y)).derivative)=F y := hy.1
    have hxG : chargedPhysicalRowB (F x) (G x)+X*(C κ⁻¹*
        (chargedPowerRowA κ c₀ (F x) (G x)+C c₀*(chargedPhysicalRowB (F x) (G x)).derivative))=G x := hx.2
    have hyG : chargedPhysicalRowB (F y) (G y)+X*(C κ⁻¹*
        (chargedPowerRowA κ c₀ (F y) (G y)+C c₀*(chargedPhysicalRowB (F y) (G y)).derivative))=G y := hy.2
    rw [hA,hB] at hxF hxG
    have hf : F x=F y := hxF.symm.trans hyF
    have hg : G x=G y := hxG.symm.trans hyG
    funext r
    rcases r with ⟨b,i⟩
    have hr : b=0 ∨ b=1 := by omega
    rcases hr with rfl|rfl
    · have hh := congrArg (fun p : ℂ[X]=>p.coeff i.val) hf
      simpa only [F,chargedCoefficientPolynomial_coeff] using hh
    · have hh := congrArg (fun p : ℂ[X]=>p.coeff i.val) hg
      simpa only [G,chargedCoefficientPolynomial_coeff] using hh
  · intro row
    let A := row.val.1
    let B := row.val.2
    let F := C κ⁻¹*(A+C c₀*B.derivative)
    let G := B+X*F
    have h := chargedPowerRow_fg_forward_inverse A B κ c₀ hκ0
    obtain ⟨hF,hB,hA⟩ := h
    have hb := chargedPowerRow_fg_bound (m+1) P κ c₀ A B F G (by simpa [Nat.add_assoc] using hκ)
      hκ0 row.property.1 row.property.2.1 row.property.2.2 hF rfl
    let x : Fin 2 × Fin (m+2)→ℂ := fun i=>if i.1=0 then F.coeff i.2.val else G.coeff i.2.val
    refine ⟨x,Subtype.ext ?_⟩
    have hf : chargedCoefficientPolynomial (fun i : Fin (m+2)=>x (0,i))=F := by
      simpa only [x,if_pos rfl] using chargedCoefficientPolynomial_reconstruct_bound (d:=m+2) (by omega) F hb.1
    have hg : chargedCoefficientPolynomial (fun i : Fin (m+2)=>x (1,i))=G := by
      simp only [x,show (1:Fin 2)≠0 by decide,if_false]
      exact chargedCoefficientPolynomial_reconstruct_bound (by omega) G hb.2
    change (chargedPowerRowA κ c₀ _ _,chargedPhysicalRowB _ _)=(A,B)
    rw [hf,hg]
    refine Prod.ext ?_ ?_
    · exact hA
    · exact hB

end FQHEResearch
