import FQHEResearch.JainCuspShiftedPowers
import FQHEResearch.JainNormal

namespace FQHEResearch.JainCuspHyperplaneSpan
open Polynomial
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspShiftedPowers

/-- Target sections are stable under the exact linear combinations
needed for the cusp-value splitting. -/
theorem target_sub_scaled (n d : ℕ) (t c : ℂ) (f g : ℂ[X])
    (hf : target n d t f) (hg : target n d t g) :
    target n d t (f-C c*g) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply le_trans (natDegree_sub_le _ _)
    exact max_le hf.1.1 ((natDegree_C_mul_le _ _).trans hg.1.1)
  · simp only [coeff_sub,coeff_C_mul]
    linear_combination hf.1.2-c*hg.1.2
  · simp [eval_sub,eval_mul,eval_C,hf.2,hg.2]

/-- Exact original Eq27 algebra, after applying the already
verified normal direction to the explicit Eq26 column. -/
theorem Eq27_scalar (t x : ℂ) :
    16*(t-1)-(12*t-8)*(x+2)+12*t^2 = (12*t-8)*(t-x) := by ring

/-- Abstract Eq30 spanning with the actual kernel basis and any
target section taking a nonzero value at the cusp. The one
nonvanishing section is the required second spectator family;
its physical identification is a separate dependency. -/
theorem target_unique_decomposition (n d : ℕ) (hd : 3≤d) (t : ℂ) (ht : t≠0)
    (g : ℂ[X]) (hg : target n d t g) (hg0 : g.eval 0≠0)
    (f : ℂ[X]) (hf : target n d t f) :
    ∃! a : ℂ × (Fin (d-2)→ℂ),
      f=C a.1*g+X^2*(X-C t)*shiftedPolynomial a.2 := by
  let c := f.eval 0 / g.eval 0
  let h := f-C c*g
  have hh : target n d t h := target_sub_scaled n d t c f g hf hg
  have h0 : h.eval 0=0 := by
    unfold h c
    simp only [eval_sub,eval_mul,eval_C]
    field_simp [hg0] <;> ring
  obtain ⟨b,hb⟩ := target_kernel_shifted_span n d hd t ht h hh h0
  have he : f=C c*g+X^2*(X-C t)*shiftedPolynomial b := by
    unfold h at hb
    linear_combination hb
  refine ⟨(c,b),he,?_⟩
  intro a ha
  have heq : C a.1*g+X^2*(X-C t)*shiftedPolynomial a.2 =
      C c*g+X^2*(X-C t)*shiftedPolynomial b := ha.symm.trans he
  have hav := congrArg (fun p : ℂ[X]=>p.eval 0) heq
  have hac : a.1=c := by
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,zero_pow (by norm_num : 2≠0),
      zero_mul,add_zero] at hav
    exact mul_right_cancel₀ hg0 hav
  apply Prod.ext
  · exact hac
  · apply target_kernel_shifted_unique d t
    rw [hac] at heq
    exact add_left_cancel heq

/-- d=2 case of Eq6/Eq30: no singular-cusp vanishing direction
exists, so the single nonzero-cusp target section spans it. -/
theorem target_degree_two (n : ℕ) (t : ℂ) (ht : t≠0)
    (g : ℂ[X]) (hg : target n 2 t g) (hg0 : g.eval 0≠0)
    (f : ℂ[X]) (hf : target n 2 t f) :
    ∃ c : ℂ, f=C c*g := by
  let c := f.eval 0/g.eval 0
  let h := f-C c*g
  have hh : target n 2 t h := target_sub_scaled n 2 t c f g hf hg
  have h0 : h.eval 0=0 := by
    unfold h c
    simp only [eval_sub,eval_mul,eval_C]
    field_simp [hg0] <;> ring
  obtain ⟨r,hr,hd⟩ := target_kernel_factor n 2 t ht h hh h0
  have hz : r=0 := hd.resolve_right (by omega)
  rw [hz,mul_zero] at hr
  refine ⟨c,?_⟩
  unfold h at hr
  exact sub_eq_zero.mp hr

end FQHEResearch.JainCuspHyperplaneSpan
