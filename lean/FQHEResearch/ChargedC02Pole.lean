import FQHEResearch.ChargedC02Readout

/-! The pole at an old centre in (B.49). Clearing y−w makes the
coincident and distinct evaluations polynomial identities. -/

open Polynomial
namespace FQHEResearch.ChargedC02
noncomputable section

variable {p a : ℕ} {W F B : ℂ[X]} {κ w : ℂ}

def rho (p : ℕ) : ℂ := 2*(p:ℂ) - chargedPowerC p

theorem rho_ne (p : ℕ) : rho p ≠ 0 := by
  have hn : ((3*p+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he : (2:ℂ)*rho p = ((3*p+1 : ℕ) : ℂ) := by
    unfold rho chargedPowerC
    push_cast
    ring
  exact right_ne_zero_of_mul (he.symm ▸ hn)

def response (p : ℕ) (κ w : ℂ) (W F B : ℂ[X]) : ℂ[X] :=
  (X-C w)*(W*(C κ*F - C (chargedPowerC p)*B.derivative) +
    C (rho p)*W.derivative*B) + C (p:ℂ)*W*B

theorem response_off (he : response p κ w W F B = 0) (v : ℂ)
    (hv : v ≠ w) (hW : W.eval v = 0) (hd : W.derivative.eval v ≠ 0) : B.eval v = 0 := by
  have h := congrArg (eval v) he
  simp only [response,eval_add,eval_mul,eval_sub,eval_X,eval_C,hW,zero_mul,mul_zero,
    add_zero,zero_add,eval_zero] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hv))).resolve_left
    (mul_ne_zero (rho_ne p) hd)

theorem response_at (he : response p κ w W F B = 0)
    (hW : W.eval w = 0) (hd : W.derivative.eval w ≠ 0) (hF : F.eval w = 0)
    (hB : B.eval w = 0) : B.derivative.eval w = 0 := by
  obtain ⟨U,hu⟩ := (dvd_iff_isRoot.mpr (show W.IsRoot w from hW))
  obtain ⟨V,hv⟩ := (dvd_iff_isRoot.mpr (show B.IsRoot w from hB))
  have hu' : U.eval w = W.derivative.eval w := by rw [hu,derivative_mul]; simp
  have hv' : V.eval w = B.derivative.eval w := by rw [hv,derivative_mul]; simp
  have h : U*(C κ*F - C (chargedPowerC p)*B.derivative) +
      C (rho p)*W.derivative*V + C (p:ℂ)*U*V = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero w))
    rw [mul_zero,← he,response,hu,hv]
    ring
  have h' := congrArg (eval w) h
  simp only [eval_add,eval_mul,eval_C,eval_sub,hF,hu',hv',eval_zero] at h'
  have hn : ((2*p+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : ((2*p+1 : ℕ) : ℂ)*W.derivative.eval w*B.derivative.eval w = 0 := by
    unfold rho chargedPowerC at h'
    push_cast
    linear_combination h'
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn hd)

theorem response_sum (T : Tensor a 2) (p : ℕ) (κ w : ℂ) (W : ℂ[X]) :
    response p κ w W (first T w) (numerator T w) =
      ∑ i, C (outer T w i) * response p κ w W (chargedBasisF i) (chargedPowerBasisB i) := by
  simp only [response,first,numerator,map_sum,derivative_C_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end FQHEResearch.ChargedC02
