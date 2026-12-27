import FQHEResearch.ChargedB04Penalty

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

private theorem vandermonde_prod {q : ℕ} (z : Fin q → ℂ) :
    (Matrix.vandermonde z).det =
      ∏ i : Fin q, ∏ j : Fin q, if i<j then z j-z i else 1 := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  have he : (Finset.univ : Finset (Fin q)).filter (fun j=>i<j)=Finset.Ioi i := by
    ext j
    simp
  rw [←he,Finset.prod_filter]

private theorem vandermonde_cons {q : ℕ} (z : Fin (q+1) → ℂ) :
    (Matrix.vandermonde z).det =
      (∏ j : Fin q, (z j.succ - z 0))*(Matrix.vandermonde (Fin.tail z)).det := by
  rw [vandermonde_prod,vandermonde_prod,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,Fin.tail,lt_self_iff_false,Fin.succ_lt_succ_iff,
    Fin.succ_pos,show ∀ i : Fin q, ¬ i.succ < 0 from fun i=>not_lt.mpr (Fin.succ_pos i).le,if_true,if_false,one_mul]

/-- Complete product of pair readout normalizations. In particular
the trimer weight W contributes two evaluations per pair. -/
theorem pair_product (s m : ℕ) (v : Fin (m+1) → ℂ) (W : ℂ[X]) :
    pairScalar s m v W =
      (chargedPowerPairScalar s 1)^(m+1) * (∏ i, W.eval (v i))^2 *
      (Matrix.vandermonde v).det^(4*s) := by
  induction m generalizing W with
  | zero =>
    rw [pairScalar,vandermonde_prod]
    simp
  | succ m ih =>
    rw [pairScalar,ih,vandermonde_cons v,Fin.prod_univ_succ (fun i=>W.eval (v i))]
    simp only [eval_mul,eval_pow,eval_sub,eval_X,eval_C,Finset.prod_mul_distrib,
      Finset.prod_pow,Fin.tail,mul_pow]
    rw [←pow_mul,show 2*s*2=4*s by omega,pow_succ _ (m+1)]
    ring

noncomputable def prefactor (s m : ℕ) : ℂ :=
  alpha s * (chargedPowerPairScalar s 1)^(m+1) *
    ((beta s:ℂ)+((m+1:ℕ):ℂ)*(gamma s:ℂ)-((s*slots m:ℕ):ℂ))

theorem prefactor_ne (s m : ℕ) (hs : 1 ≤ s) : prefactor s m ≠ 0 := by
  have h := weight_ne s m hs
  rw [Nat.cast_one,one_mul] at h
  exact mul_ne_zero (mul_ne_zero (alpha_ne s)
    (pow_ne_zero _ (chargedPowerPairScalar_ne s hs 1 one_ne_zero))) (sub_ne_zero.mpr h)

/-- The two types of edges in B.26 have powers 6s+2 and 4s+2. -/
noncomputable def cross (s m : ℕ) (w : ℂ) (v : Fin (m+1) → ℂ) : ℂ :=
  (∏ j,(v j-w))^(6*s+2)*(Matrix.vandermonde v).det^(4*s+2)

theorem cross_ne (s m : ℕ) (w : ℂ) (v : Fin (m+1) → ℂ)
    (hv : Function.Injective v) (hw : ∀ j,w≠v j) : cross s m w v ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (hw i).symm)))
    (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.mpr hv))

theorem factor_eq (s m : ℕ) (w : ℂ) (v : Fin (m+1) → ℂ) :
    mixedFactor s m 1 ((s*slots m:ℕ):ℂ) (fun _=>w) v =
      prefactor s m * cross s m w v := by
  rw [mixedFactor,vandermonde_cons,pair_product]
  simp only [chargedQPGroupCenters,Fin.tail,Fin.cons_zero,Fin.cons_succ,trimerScalar,trimerWeight,
    eval_mul,eval_one,eval_pow,eval_sub,eval_X,eval_C,one_pow,one_mul,mul_one,Finset.prod_pow,
    Nat.cast_one,prefactor,cross,Fin.tail_cons]
  rw [←pow_mul,show 3*s*2=6*s by omega,pow_add,pow_add]
  ring

end FQHEResearch.SingleQP
