import FQHEResearch.ChargedF05JetDet
import FQHEResearch.ChargedF05BMatrix
import FQHEResearch.ChargedF05Expand
import FQHEResearch.ChargedF05Symmetric

/-! Simultaneous readouts at every choice of distinct centers. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows

variable {k m n p : ℕ}

def image (p : ℕ) (J : Chart k 0 → V (m+1) →ₗ[ℂ] V n) :
    Submodule ℂ (Chart k 0 → V n) where
  carrier := {T | ∃ F ∈ U m p, ∀ q, J q F = T q}
  zero_mem' := ⟨0,Submodule.zero_mem _,fun _ => map_zero _⟩
  add_mem' := by
    rintro T S ⟨F,hF,h⟩ ⟨G,hG,g⟩
    exact ⟨F+G,Submodule.add_mem _ hF hG,fun q => by rw [map_add,h,g]; rfl⟩
  smul_mem' := by
    rintro a T ⟨F,hF,h⟩
    exact ⟨a • F,Submodule.smul_mem _ _ hF,fun q => by rw [map_smul,h]; rfl⟩

def J1 (p : ℕ) (q : Chart 1 0) : V (n+3) →ₗ[ℂ] V (n+1) := oneRead p (q.w 0)
def J2 (p : ℕ) (q : Chart 2 0) : V (n+5) →ₗ[ℂ] V (n+1) := twoRead p (q.w 0) (q.w 1)

abbrev I1 (p n : ℕ) := image p (J1 (n:=n) p)
abbrev I2 (p n : ℕ) := image p (J2 (n:=n) p)

theorem lift_left (hp : 1 ≤ p) (f : Uni) (G : V (n+2)) (hG : Sym G) :
    (fun q => chargedPowerPairScalar p 1 • bridge p 1 0 (oneInput p (q.w 0))
      (C (f.eval (q.w 0)) * pinOne q (chargedVandermonde * G))) ∈ I1 p n := by
  let L : V (n+2) →ₗ[ℂ] (Chart 1 0 → V (n+1)) :=
    { toFun := fun H q => chargedPowerPairScalar p 1 • bridge p 1 0 (oneInput p (q.w 0))
        (C (f.eval (q.w 0)) * pinOne q H)
      map_add' := by intros; funext q; simp only [map_add,mul_add,smul_add,Pi.add_apply]
      map_smul' := by
        intro a H; funext q
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_C_mul,pinOne,pin,
          map_mul,chargedResidueHeadSpecialize_C]
        rw [mul_left_comm _ (C a),← smul_eq_C_mul _ a,map_smul,smul_eq_C_mul,mul_left_comm] }
  change chargedVandermonde * G ∈ (I1 p n).comap L
  refine BBlock_span ?_ G hG
  intro g
  refine ⟨localDet p (singleRows p f g),localDet_mem _ _,fun q => ?_⟩
  change oneRead p (q.w 0) _ = chargedPowerPairScalar p 1 • bridge p 1 0 (oneInput p (q.w 0))
    (C (f.eval (q.w 0))*pin (n+1) (q.w 0) (BBlock g))
  rw [jet_one hp,one_block]

theorem lift_right (hp : 1 ≤ p) (f h : Uni) (G : V (n+3)) (hG : Sym G) :
    (fun q => (chargedPowerPairScalar p 1)^2 • bridge p 1 0 (twoInput p (q.w 0) (q.w 1))
      (C (f.eval (q.w 1)*h.eval (q.w 0) - f.eval (q.w 0)*h.eval (q.w 1)) *
        pinTwo q (chargedVandermonde * G))) ∈ I2 p n := by
  let L : V (n+3) →ₗ[ℂ] (Chart 2 0 → V (n+1)) :=
    { toFun := fun H q => (chargedPowerPairScalar p 1)^2 • bridge p 1 0
        (twoInput p (q.w 0) (q.w 1))
        (C (f.eval (q.w 1)*h.eval (q.w 0) - f.eval (q.w 0)*h.eval (q.w 1)) * pinTwo q H)
      map_add' := by intros; funext q; simp only [map_add,mul_add,smul_add,Pi.add_apply]
      map_smul' := by
        intro a H; funext q
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_C_mul,pinTwo,RingHom.comp_apply,pin,
          map_mul,chargedResidueHeadSpecialize_C]
        rw [mul_left_comm _ (C a),← smul_eq_C_mul _ a,map_smul,smul_eq_C_mul,mul_left_comm] }
  change chargedVandermonde * G ∈ (I2 p n).comap L
  refine BBlock_span ?_ G hG
  intro g
  refine ⟨localDet p (doubleRows p f h g),localDet_mem _ _,fun q => ?_⟩
  change twoRead p (q.w 0) (q.w 1) _ = (chargedPowerPairScalar p 1)^2 • bridge p 1 0
    (twoInput p (q.w 0) (q.w 1)) (C (f.eval (q.w 1)*h.eval (q.w 0) - f.eval (q.w 0)*h.eval (q.w 1)) *
      pin (n+1) (q.w 1) (pin (n+2) (q.w 0) (BBlock g)))
  rw [jet_two hp,two_block]

end FQHEResearch.OrbitalWindow.Mark
