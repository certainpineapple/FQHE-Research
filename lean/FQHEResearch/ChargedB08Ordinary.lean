import FQHEResearch.ChargedB08Span
import FQHEResearch.ChargedB01PowerPhysicalBasis

/-! The one-conjugate cutoff gives precisely the B.3 row space after
taking bounded input and output coefficients. -/

namespace FQHEResearch.Promotion
open Polynomial JainSphereChart JainSphereProjectionActual JainSpherePhysicalRows

abbrev Op := ℂ[X] × ℂ[X]

noncomputable def action (P m : ℕ) : Op →ₗ[ℂ] Row P m where
  toFun D k j := (D.1 * X^k.val + D.2 * derivative (X^k.val)).coeff j.val
  map_add' D E := by
    funext k j
    simp only [Prod.fst_add,Prod.snd_add,add_mul,coeff_add,Pi.add_apply]
    ring
  map_smul' z D := by
    funext k j
    simp only [Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,← smul_add,coeff_smul,
      Pi.smul_apply,RingHom.id_apply]

variable {P m : ℕ}

def low (i : Fin (m+2)) (t : Bool) : Mode m :=
  if t then ⟨m+1-i.val,i.val,1,0,by omega⟩ else ⟨m+1-i.val,i.val,0,1,by omega⟩

noncomputable def spin (P m : ℕ) (f g : ℂ[X]) : Op :=
  (chargedB01SpinorA P m f g,chargedB01SpinorB f g)

theorem low_row (i : Fin (m+2)) (t : Bool) (k : Fin (P+1)) (j : Fin (P+m+1)) :
    (low i t).row P k j = basisProjectionCoeff (P+m) (i.val+k.val) t j := by
  unfold Mode.row basisProjectionCoeff
  congr 1
  funext x φ
  rw [← Mode.mul,Mode.spinor,mul_assoc,hol_mul]
  cases t <;> simp only [low,rowInput,if_true,Bool.false_eq_true,if_false]
    <;> rw [show m+1-i.val+(P-k.val) = P+m+1-(i.val+k.val) by omega]

theorem low_action (P : ℕ) (i : Fin (m+2)) (t : Bool) :
    (((P+m:ℕ):ℂ)+2) • (low i t).row P =
      action P m (spin P m (if t then X^i.val else 0) (if t then 0 else X^i.val)) := by
  funext k j
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,low_row,
    chargedB01SphereMonomialCoeff _ _ (by omega)]
  change _ = (chargedB01SpinorA _ _ _ _ * X^k.val +
    chargedB01SpinorB _ _ * derivative (X^k.val)).coeff j.val
  rw [← chargedB01SpinorRow_product,Nat.cast_add]
  cases t <;> simp [pow_add,chargedB01AffineU]

theorem band_le_action (P m : ℕ) :
    band P m 1 ≤ (chargedOriginalRowSpace m (P:ℂ)).map (action P m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  have he := w.balance
  unfold Mode.depth at hw
  by_cases h : w.depth = 0
  · have ha : w.a = 0 := by unfold Mode.depth at h; omega
    have hb : w.b = 0 := by unfold Mode.depth at h; omega
    refine ⟨(X^w.v,0),?_,?_⟩
    · refine ⟨(chargedQP_degree_iff_coeff (m+1) _).1 (by rw [natDegree_X_pow]; omega),
        fun i _ => by simp,?_⟩
      simp [coeff_X_pow,show w.v ≠ m+1 by omega,show m+1 ≠ w.v by omega]
    · funext k j
      change (X^w.v * X^k.val + 0 * _).coeff j.val = _
      rw [zero_mul,add_zero,← pow_add,coeff_X_pow]
      by_cases h' : j.val = w.v+k.val
      · rw [w.diag k j (by omega),show w.u+(P-k.val) = P+m-j.val by omega,← h']
        simp [div_self (show (JainProjectionWeights.sphereNorm (P+m-j.val) j.val:ℂ) ≠ 0
          by exact_mod_cast JainProjectionWeights.sphereNorm_ne _ _)]
      · rw [w.off k j (by omega)]
        simp [h',Ne.symm h']
  · let i : Fin (m+2) := ⟨w.v,by omega⟩
    let t := decide (w.a = 1)
    have hl : w = low i t := by
      unfold Mode.depth at h
      obtain ⟨u,v,a,b,e⟩ := w
      change a+b ≤ 1 at hw
      change a+b ≠ 0 at h
      by_cases ha : a = 1
      · have hb : b = 0 := by omega
        have hu : u = m+1-v := by omega
        simp [t,i,low,ha,hb,hu]
      · have ha' : a = 0 := by omega
        have hb : b = 1 := by omega
        have hu : u = m+1-v := by omega
        simp [t,i,low,ha',hb,hu]
    rw [hl]
    apply (Submodule.smul_mem_iff _ (show (((P+m:ℕ):ℂ)+2) ≠ 0 by
      exact_mod_cast (show P+m+2 ≠ 0 by omega))).mp
    rw [low_action]
    refine ⟨_,chargedB01SpinorRow_mem _ _ _ _ ?_,rfl⟩
    constructor <;> apply (chargedQP_degree_iff_coeff (m+1) _).1
      <;> split <;> simp <;> omega

end FQHEResearch.Promotion
