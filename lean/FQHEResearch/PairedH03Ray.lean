import FQHEResearch.PairedH03Pinned

/-! Evaluate the three channels of (V.4) on a common-center ray. -/
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal SingleHole Polynomial

variable {N : ℕ} {e : Sites N} {z u : Fin (N+1) → ℂ}

theorem ray_order {n : ℕ} {Q : P N} (hz : ∀ i, z (e i) = z (e 0))
    (h : Q ∈ relativeIdeal (e 0) (cluster e) n) :
    X^n ∣ line z u Q := by
  rw [← Ideal.mem_span_singleton,← Ideal.mem_comap]
  refine (show relativeIdeal (e 0) (cluster e) n ≤
    Ideal.comap (line z u) (Ideal.span {X^n}) from ?_) h
  apply Ideal.span_le.mpr
  rintro _ ⟨w,rfl⟩
  rw [SetLike.mem_coe,Ideal.mem_comap,Ideal.mem_span_singleton,relativeGenerator,map_prod]
  rw [show X^n = ∏ _ : Fin n, (X : ℂ[X]) by simp]
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  have he : z (w i).val = z (e 0) := by
    obtain ⟨l,_,hl⟩ := Finset.mem_map.mp (w i).prop
    rw [← hl,hz]
  rw [diff,map_sub,line_X,line_X,he,add_sub_add_left_eq_sub,← sub_mul]
  exact dvd_mul_left _ _

def rayA (x y : ℂ) := x^2*(x-1)^2*y^2*(y-1)^2*(y-x)^2
def rayB (x y : ℂ) := x^2*(x-1)^2*y^2*(y-1)^2*(x-y)^2*(x-1/2)*(y-1/2)
def rayC (x y : ℂ) := x^2*(x-1)^2*y^2*(y-1)^2*(x*(x-1)*y*(y-1))

theorem ray_channels (hz : ∀ i, z (e i) = z (e 0)) {x y : ℂ}
    (hu : u ∘ e = ![0,0,1,1,x,y]) :
    let w : P N := MvPolynomial.X (e 0)
    let v : P N := MvPolynomial.X (e 2)
    let a : P N := MvPolynomial.X (e 4)
    let b : P N := MvPolynomial.X (e 5)
    line z u (channelA w v a b) = X^18 * C (rayA x y) ∧
    line z u (channelB w v a b) = X^18 * C (rayB x y) ∧
    line z u (channelC w v a b) = X^18 * C (rayC x y) := by
  have hw : u (e 0) = 0 := congrFun hu 0
  have hv : u (e 2) = 1 := congrFun hu 2
  have ha : u (e 4) = x := congrFun hu 4
  have hb : u (e 5) = y := congrFun hu 5
  have hc : line z u (MvPolynomial.C (1/2)) = C (1/2) := by simp [line]
  have hmid (A : ℂ[X]) : C (1/2 : ℂ) * (A + (A + X)) = A + C (1/2 : ℂ)*X := by
    have he : (C (1/2 : ℂ) + C (1/2 : ℂ) : ℂ[X]) = 1 := by rw [← map_add]; norm_num
    rw [← add_assoc,mul_add,mul_add,← add_mul,he,one_mul]
  simp only [channelA,channelB,channelC,common,map_pow,map_mul,map_sub,map_add,hc,
    line_X,hz,hw,hv,ha,hb,map_zero,zero_mul,map_one,one_mul,add_zero,
    rayA,rayB,rayC,hmid,add_sub_add_left_eq_sub]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem ray_coeff (a : ℂ) (Q : ℂ[X]) : (X^18*C a*Q).coeff 18 = a*Q.coeff 0 := by
  rw [mul_assoc]
  change (X^18*(C a*Q)).coeff (0+18) = _
  rw [coeff_X_pow_mul,coeff_C_mul]

theorem ray_jet (hz : ∀ i, z (e i) = z (e 0)) {x y : ℂ}
    (hu : u ∘ e = ![0,0,1,1,x,y]) (a b c : P N) :
    (line z u (jet e a b c)).coeff 18 = rayA x y * MvPolynomial.eval z a +
      rayB x y * MvPolynomial.eval z b + rayC x y * MvPolynomial.eval z c := by
  obtain ⟨hA,hB,hC⟩ := ray_channels hz hu
  simp only [jet,map_add,map_mul,hA,hB,hC,coeff_add,ray_coeff,line_zero]

end FQHEResearch.PairedH03
