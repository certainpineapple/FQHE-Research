import FQHEResearch.ChargedF05Amplitude
import FQHEResearch.ChargedF05Flip
import FQHEResearch.ChargedF05Times

/-! The actual two-center readout takes an alternating center
coefficient. The signed physical amplitude changes sign when the
centers exchange. We preserve that sign; arbitrary symbols are
handled by antisymmetrization, not by assuming their symmetry. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n p : ℕ}

theorem proj_flip (p : ℕ) (q : Chart 2 0) (F : V (n+1)) :
    proj p (flip q) F = proj p q F := by
  have hN : N (flip q) p = N q p := by
    rw [N_root p (flip q) (by decide) (by decide),
      N_root p q (by decide) (by decide),W_flip]
  unfold proj
  rw [W_flip,hN]

/-- Alternating center polynomials are sums of elementary
antisymmetric products of two univariate polynomials, exactly the
factor supplied by the two marked rows of proj_two. -/
theorem proj_anti_center (hp : 1 ≤ p) (H : Center 2)
    (G : V (n+3)) (hG : Sym G) :
    (fun q : Chart 2 0 => signedAmp p n q *
      (C (eval q.w H - eval (flip q).w H) * proj p q (pinTwo q G))) ∈ I2 p n := by
  induction H using MvPolynomial.induction_on' with
  | add F H hF hH =>
    have h := (I2 p n).add_mem hF hH
    convert h using 1
    funext q
    simp only [map_add,add_sub_add_comm,mul_add,add_mul,Pi.add_apply]
  | monomial d a =>
    let f : Uni := Polynomial.X ^ d 1
    let h : Uni := Polynomial.X ^ d 0
    have hin := (I2 p n).smul_mem a (proj_two (n:=n) hp f h G hG)
    convert hin using 1
    funext q
    simp only [Pi.smul_apply,smul_eq_C_mul,eval_monomial,f,h,Polynomial.eval_pow,Polynomial.eval_X]
    rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
    simp only [Fin.prod_univ_two,flip_zero,flip_one]
    rw [show a * (q.w 0 ^ d 0 * q.w 1 ^ d 1) -
        a * (q.w 1 ^ d 0 * q.w 0 ^ d 1) =
        a * (q.w 1 ^ d 1 * q.w 0 ^ d 0 - q.w 0 ^ d 1 * q.w 1 ^ d 0) by ring,map_mul]
    ring

/-- An arbitrary center weight times an arbitrary symbol can be
antisymmetrized inside the actual physical two-row readout. -/
theorem proj_symbol_two_anti (hp : 1 ≤ p) (H : Center 2) (F : Symbol 2) :
    (fun q : Chart 2 0 => signedAmp p n q *
      (C (eval q.w H) * proj p q (realize q (n+1) F) -
        C (eval (flip q).w H) * proj p (flip q) (realize (flip q) (n+1) F))) ∈ I2 p n := by
  let R : (Chart 2 0 → V (n+1)) → Prop := fun T =>
    (fun q => signedAmp p n q *
      (C (eval q.w H) * proj p q (T q) -
        C (eval (flip q).w H) * proj p (flip q) (T (flip q)))) ∈ I2 p n
  apply expand (pinTwo (n:=n+1)) pinTwo_restrict R _ _ _ F
  · intro T S hT hS
    dsimp only [R] at hT hS ⊢
    simp only [map_add,mul_add,add_sub_add_comm]
    exact (I2 p n).add_mem hT hS
  · intro T S hT hS
    dsimp only [R] at hT hS ⊢
    have h := (I2 p n).sub_mem hT hS
    convert h using 1
    funext q
    simp only [map_sub,mul_sub,Pi.sub_apply]
    ring
  · intro K G hG
    dsimp only [R]
    have h := proj_anti_center (n:=n) hp (H*K) G hG
    convert h using 1
    funext q
    have hc (r : Chart 2 0) (a : ℂ) (L : V (n+1)) :
        proj p r (C a * L) = C a * proj p r L := by
      rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]
    have hc' (r : Chart 2 0) (a : ℂ) (L : V (n+1)) :
        proj p r (L * C a) = C a * proj p r L := by
      rw [mul_comm L (C a),hc]
    simp only [hc,hc',pin_flip _ G hG,proj_flip,map_mul,map_sub]
    ring

end FQHEResearch.OrbitalWindow.Mark
