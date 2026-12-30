import FQHEResearch.ChargedB03Residual

/-! Along a line with four independent velocities, the first
two Taylor coefficients are linear and quadratic in the velocities.
There is no degree restriction on the original polynomial. -/

namespace FQHEResearch.SingleHole
open Polynomial

noncomputable def line {I : Type} (z u : I → ℂ) :
    MvPolynomial I ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom C (fun r => C (z r) + C (u r)*X)

theorem line_zero {I : Type} (z u : I → ℂ) (F : MvPolynomial I ℂ) :
    (line z u F).coeff 0 = MvPolynomial.eval z F := by
  rw [coeff_zero_eq_eval_zero]
  induction F using MvPolynomial.induction_on with
  | C c => simp [line]
  | add F G hF hG => rw [map_add,eval_add,hF,hG,map_add]
  | mul_X F r hF => rw [map_mul,eval_mul,hF,map_mul]; simp [line]

abbrev Four := ℂ → ℂ → ℂ → ℂ → ℂ

def First (f : Four) : Prop := ∃ a b c d : ℂ, ∀ u v x y : ℂ,
  f u v x y = a*u + b*v + c*x + d*y

def Second (f : Four) : Prop := ∃ a b c d e f' g h i j : ℂ, ∀ u v x y : ℂ,
  f u v x y = a*u^2 + b*v^2 + c*x^2 + d*y^2 + e*u*v + f'*u*x + g*u*y +
    h*v*x + i*v*y + j*x*y

variable {f g : Four}

theorem First.add (hf : First f) (hg : First g) : First (fun u v x y => f u v x y + g u v x y) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨a',b',c',d',h'⟩ := hg
  exact ⟨a+a',b+b',c+c',d+d',fun u v x y => by dsimp only; rw [h,h']; ring⟩

theorem First.scale (hf : First f) (w : ℂ) : First (fun u v x y => f u v x y * w) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  exact ⟨a*w,b*w,c*w,d*w,fun u v x y => by dsimp only; rw [h]; ring⟩

theorem First.mul (hf : First f) (hg : First g) :
    Second (fun u v x y => f u v x y * g u v x y) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨a',b',c',d',h'⟩ := hg
  exact ⟨a*a',b*b',c*c',d*d',a*b'+a'*b,a*c'+a'*c,a*d'+a'*d,
    b*c'+b'*c,b*d'+b'*d,c*d'+c'*d,fun u v x y => by dsimp only; rw [h,h']; ring⟩

theorem Second.add (hf : Second f) (hg : Second g) :
    Second (fun u v x y => f u v x y + g u v x y) := by
  obtain ⟨a,b,c,d,e,l,m,n,i,j,H⟩ := hf
  obtain ⟨a',b',c',d',e',l',m',n',i',j',H'⟩ := hg
  exact ⟨a+a',b+b',c+c',d+d',e+e',l+l',m+m',n+n',i+i',j+j',
    fun u v x y => by dsimp only; rw [H,H']; ring⟩

theorem Second.scale (hf : Second f) (w : ℂ) : Second (fun u v x y => f u v x y * w) := by
  obtain ⟨a,b,c,d,e,l,m,n,i,j,H⟩ := hf
  exact ⟨a*w,b*w,c*w,d*w,e*w,l*w,m*w,n*w,i*w,j*w,fun u v x y => by dsimp only; rw [H]; ring⟩

theorem line_jets {I : Type} (z : I → ℂ) (s : ℂ → ℂ → ℂ → ℂ → I → ℂ)
    (hs : ∀ r, First (fun u v x y => s u v x y r)) (F : MvPolynomial I ℂ) :
    First (fun u v x y => (line z (s u v x y) F).coeff 1) ∧
    Second (fun u v x y => (line z (s u v x y) F).coeff 2) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    exact ⟨⟨0,0,0,0,by simp [line]⟩,⟨0,0,0,0,0,0,0,0,0,0,by simp [line]⟩⟩
  | add F G hF hG =>
    simp only [map_add,coeff_add]
    exact ⟨hF.1.add hG.1,hF.2.add hG.2⟩
  | mul_X F r hF =>
    have he (u : I → ℂ) (n : ℕ) : (line z u (F*MvPolynomial.X r)).coeff (n+1) =
        (line z u F).coeff (n+1)*z r + u r * (line z u F).coeff n := by
      rw [map_mul,show line z u (MvPolynomial.X r) = C (z r) + C (u r)*X by simp [line],
        mul_add,← mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X,coeff_mul_C,mul_comm (u r)]
    simp only [he _ 0,he _ 1,line_zero]
    exact ⟨(hF.1.scale _).add ((hs r).scale _),(hF.2.scale _).add ((hs r).mul hF.1)⟩

end FQHEResearch.SingleHole
