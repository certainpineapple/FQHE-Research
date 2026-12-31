import Mathlib.Tactic.Ring

/-! JK02 matching expansion's elementary square-zero identity.
The variables are later instantiated by the independent square-zero
derivative markers in the polynomial jet algebra. No analytic or
rational-function derivative API is needed for this local step. -/

namespace FQHEResearch.JainJK02MatchingEdge

variable {R : Type*} [CommRing R]

theorem one_add_sqzero_pow (x : R) (hx : x*x=0) (q : ℕ) :
    (1+x)^q=1+(q:R)*x := by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [pow_succ,ih,Nat.cast_succ]
    calc
      _=1+((q:R)+1)*x+(q:R)*(x*x) := by ring
      _=_ := by rw [hx,mul_zero,add_zero]

theorem two_marker_factor (x y : R) (hx : x*x=0) (hy : y*y=0) :
    1+x+y=(1+x)*(1+y)*(1-x*y) := by
  calc
    _ = (1+x)*(1+y)*(1-x*y)+y*(x*x)+x*(y*y)+(x*x)*(y*y) := by ring
    _ = _ := by simp only [hx,hy,mul_zero,zero_mul,add_zero]

/-- Exact q-fold shifted edge, factored into separate endpoint
markers and one bilinear pair correction. For x=-ε_i/d,
y=ε_j/d the last term is +q ε_i ε_j/d² as required. -/
theorem powered_edge_factor (x y : R) (hx : x*x=0) (hy : y*y=0) (q : ℕ) :
    (1+x+y)^q=(1+(q:R)*x)*(1+(q:R)*y)*(1-(q:R)*x*y) := by
  have hxy : (- (x*y)) * (-(x*y))=0 := by
    calc
      _=(x*x)*(y*y):=by ring
      _=0:=by rw [hx,zero_mul]
  rw [two_marker_factor x y hx hy,mul_pow,mul_pow,
    one_add_sqzero_pow x hx,one_add_sqzero_pow y hy]
  rw [sub_eq_add_neg,one_add_sqzero_pow (-(x*y)) hxy]
  ring

/-- Endpoint factors sharing a marker accumulate linearly,
not quadratically. -/
theorem combine_endpoint (u v x : R) (hx : x*x=0) :
    (1+u*x)*(1+v*x)=1+(u+v)*x := by
  calc
    _=1+(u+v)*x+u*v*(x*x):=by ring
    _=_:=by rw [hx,mul_zero,add_zero]

/-- Two pair factors incident at the same endpoint vanish.
This is the reason only disjoint partial matchings survive. -/
theorem repeated_endpoint_zero (u v x y z : R) (hx : x*x=0) :
    (u*x*y)*(v*x*z)=0 := by
  calc
    _=u*v*y*z*(x*x):=by ring
    _=0:=by rw [hx,mul_zero]

end FQHEResearch.JainJK02MatchingEdge
