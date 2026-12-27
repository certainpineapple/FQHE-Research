import FQHEResearch.ChargedB01PhysicalMap
import FQHEResearch.ChargedRowCoordinates
import FQHEResearch.ChargedMultiplyMatrix

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Original Eq5 exactly, a=m+2. -/
noncomputable def chargedOriginalRowSpace (m : ℕ) (P : ℂ) : Submodule ℂ (ℂ[X] × ℂ[X]) where
  carrier := {v | chargedCoeffBound (m+2) v.1 ∧ chargedCoeffBound (m+3) v.2 ∧
    v.1.coeff (m+1) = -P*v.2.coeff (m+2)}
  zero_mem' := by simp [chargedCoeffBound]
  add_mem' := by
    intro x y hx hy
    obtain ⟨hxA,hxB,hxT⟩ := hx
    obtain ⟨hyA,hyB,hyT⟩ := hy
    refine ⟨?_,?_,?_⟩
    · intro i hi
      change (x.1+y.1).coeff i=0
      rw [coeff_add,hxA i hi,hyA i hi,add_zero]
    · intro i hi
      change (x.2+y.2).coeff i=0
      rw [coeff_add,hxB i hi,hyB i hi,add_zero]
    · change (x.1+y.1).coeff (m+1)=-P*(x.2+y.2).coeff (m+2)
      rw [coeff_add,coeff_add,hxT,hyT]
      ring
  smul_mem' := by
    intro c x hx
    obtain ⟨hA,hB,hT⟩ := hx
    refine ⟨?_,?_,?_⟩
    · intro i hi
      change (c • x.1).coeff i=0
      simp only [Algebra.smul_def,Polynomial.algebraMap_eq,coeff_C_mul]
      rw [hA i hi,mul_zero]
    · intro i hi
      change (c • x.2).coeff i=0
      simp only [Algebra.smul_def,Polynomial.algebraMap_eq,coeff_C_mul]
      rw [hB i hi,mul_zero]
    · change (c • x.1).coeff (m+1)=-P*(c • x.2).coeff (m+2)
      simp only [Algebra.smul_def,Polynomial.algebraMap_eq,coeff_C_mul]
      rw [hT]
      ring

theorem chargedCoefficientPolynomial_bound {d : ℕ} (hd : 0<d) (x : Fin d→ℂ) :
    chargedCoeffBound d (chargedCoefficientPolynomial x) := by
  intro i hi
  exact coeff_eq_zero_of_natDegree_lt ((chargedCoefficientPolynomial_degree hd x).trans_le hi)

theorem chargedCoefficientPolynomial_reconstruct_bound {d : ℕ} (hd : 0<d)
    (p : ℂ[X]) (hp : chargedCoeffBound d p) :
    chargedCoefficientPolynomial (fun i : Fin d=>p.coeff i.val)=p := by
  ext i
  by_cases hi : i<d
  · exact chargedCoefficientPolynomial_coeff (fun j : Fin d=>p.coeff j.val) ⟨i,hi⟩
  · rw [chargedCoefficientPolynomial_bound hd _ i (by omega),hp i (by omega)]

theorem chargedCoefficientPolynomial_add {d : ℕ} (x y : Fin d→ℂ) :
    chargedCoefficientPolynomial (x+y)=chargedCoefficientPolynomial x+chargedCoefficientPolynomial y := by
  simp only [chargedCoefficientPolynomial,Pi.add_apply,C_add,add_mul,Finset.sum_add_distrib]

theorem chargedCoefficientPolynomial_smul {d : ℕ} (c : ℂ) (x : Fin d→ℂ) :
    chargedCoefficientPolynomial (c • x)=C c*chargedCoefficientPolynomial x := by
  simp only [chargedCoefficientPolynomial,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

noncomputable def chargedOriginalRowCoordinates (m : ℕ) (P κ : ℂ)
    (hκ : κ=P-((m+2:ℕ):ℂ)/2) :
    (Fin 2 × Fin (m+2)→ℂ)→ₗ[ℂ]chargedOriginalRowSpace m P where
  toFun x :=
    let F := chargedCoefficientPolynomial (fun i=>x (0,i))
    let G := chargedCoefficientPolynomial (fun i=>x (1,i))
    ⟨(chargedPhysicalRowA κ F G,chargedPhysicalRowB F G),
      chargedRow_fg_inverse_bound (m+1) P κ F G (by simpa [Nat.add_assoc] using hκ)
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
    change (chargedPhysicalRowA κ (F (x+y)) (G (x+y)),
      chargedPhysicalRowB (F (x+y)) (G (x+y))) =
      (chargedPhysicalRowA κ (F x) (G x)+chargedPhysicalRowA κ (F y) (G y),
      chargedPhysicalRowB (F x) (G x)+chargedPhysicalRowB (F y) (G y))
    rw [hF,hG]
    apply Prod.ext <;> simp only [chargedPhysicalRowA,chargedPhysicalRowB,mul_add,
      derivative_add,derivative_sub] <;> ring
  map_smul' c x := by
    let F := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (0,i))
    let G := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (1,i))
    have hF : F (c • x)=C c*F x :=
      chargedCoefficientPolynomial_smul c (fun i=>x (0,i))
    have hG : G (c • x)=C c*G x :=
      chargedCoefficientPolynomial_smul c (fun i=>x (1,i))
    apply Subtype.ext
    change (chargedPhysicalRowA κ (F (c • x)) (G (c • x)),
      chargedPhysicalRowB (F (c • x)) (G (c • x))) =
      (c • chargedPhysicalRowA κ (F x) (G x),c • chargedPhysicalRowB (F x) (G x))
    rw [hF,hG]
    apply Prod.ext <;> simp only [Algebra.smul_def,Polynomial.algebraMap_eq,
      chargedPhysicalRowA,chargedPhysicalRowB,derivative_sub,derivative_C_mul,
      derivative_mul,derivative_C,zero_mul,zero_add] <;> ring

theorem chargedOriginalRowCoordinates_bijective (m : ℕ) (P κ : ℂ)
    (hκ : κ=P-((m+2:ℕ):ℂ)/2) (hκ0 : κ≠0) :
    Function.Bijective (chargedOriginalRowCoordinates m P κ hκ) := by
  classical
  constructor
  · intro x y hxy
    let F := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (0,i))
    let G := fun z : Fin 2 × Fin (m+2)→ℂ=>chargedCoefficientPolynomial (fun i=>z (1,i))
    have hA : chargedPhysicalRowA κ (F x) (G x)=chargedPhysicalRowA κ (F y) (G y) :=
      congrArg (fun z : chargedOriginalRowSpace m P=>z.val.1) hxy
    have hB : chargedPhysicalRowB (F x) (G x)=chargedPhysicalRowB (F y) (G y) :=
      congrArg (fun z : chargedOriginalRowSpace m P=>z.val.2) hxy
    have hx := chargedRow_fg_inverse_forward (F x) (G x) κ hκ0
    have hy := chargedRow_fg_inverse_forward (F y) (G y) κ hκ0
    have hxF : C κ⁻¹*(chargedPhysicalRowA κ (F x) (G x)+
        C (1/2)*(chargedPhysicalRowB (F x) (G x)).derivative)=F x := hx.1
    have hyF : C κ⁻¹*(chargedPhysicalRowA κ (F y) (G y)+
        C (1/2)*(chargedPhysicalRowB (F y) (G y)).derivative)=F y := hy.1
    have hxG : chargedPhysicalRowB (F x) (G x)+X*(C κ⁻¹*
        (chargedPhysicalRowA κ (F x) (G x)+C (1/2)*(chargedPhysicalRowB (F x) (G x)).derivative))=G x := hx.2
    have hyG : chargedPhysicalRowB (F y) (G y)+X*(C κ⁻¹*
        (chargedPhysicalRowA κ (F y) (G y)+C (1/2)*(chargedPhysicalRowB (F y) (G y)).derivative))=G y := hy.2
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
    let F := C κ⁻¹*(A+C (1/2)*B.derivative)
    let G := B+X*F
    have h := chargedRow_fg_forward_inverse A B κ hκ0
    obtain ⟨hF,hB,hA⟩ := h
    have hb := chargedRow_fg_bound (m+1) P κ A B F G (by simpa [Nat.add_assoc] using hκ)
      hκ0 row.property.1 row.property.2.1 row.property.2.2 hF rfl
    let x : Fin 2 × Fin (m+2)→ℂ := fun i=>if i.1=0 then F.coeff i.2.val else G.coeff i.2.val
    refine ⟨x,Subtype.ext ?_⟩
    have hf : chargedCoefficientPolynomial (fun i : Fin (m+2)=>x (0,i))=F := by
      simpa only [x,if_pos rfl] using chargedCoefficientPolynomial_reconstruct_bound (d:=m+2) (by omega) F hb.1
    have hg : chargedCoefficientPolynomial (fun i : Fin (m+2)=>x (1,i))=G := by
      simp only [x,show (1:Fin 2)≠0 by decide,if_false]
      exact chargedCoefficientPolynomial_reconstruct_bound (by omega) G hb.2
    change (chargedPhysicalRowA κ _ _,chargedPhysicalRowB _ _)=(A,B)
    rw [hf,hg]
    refine Prod.ext ?_ ?_
    · exact hA
    · exact hB

end FQHEResearch
