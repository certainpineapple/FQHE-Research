import FQHEResearch.StaticD06Cells

/-! A right inverse to reading the cells. It fills a single chart
simultaneously for every degree and all sixteen Landau patterns. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

abbrev low : Spin := (false,false)

def sample (t : I) (M j k : ℕ) (F : Wave 4) : Cell :=
  (root M (t,j,k) : ℂ) • readCell (left t) M (j+2) (k+2) F

theorem coeff_left {j k n d : ℕ} (t : I) (h : k+n+j = d) (f : P 4) :
    coefficient d t f (j,k) = (root d (t,j,k) : ℂ) * rawCoeff (left t) n j k f := by
  simpa only [chart_left,order_left,h] using rawCoeff_norm (left t) n j k f

theorem sample_low {M j k : ℕ} {F : Wave 4} {f : P 4} (t : I) (hf : F ∈ Lifts M f)
    (h : j+k ≤ M) : sample t M j k F low low = coefficient M t f (j,k) := by
  have hl : arity low = 0 := rfl
  simp only [sample,Pi.smul_apply,smul_eq_mul,readCell,hl,add_zero,
    Nat.le_add_left, and_self,if_true,Nat.add_sub_cancel,low,pattern_low,hf.1]
  exact (coeff_left (n := M+4-(j+2)-(k+2)) t (by omega) _).symm

def amplitudes (M : ℕ) (t : I) (Z : Degrees → Cell) (s : Pattern 4) (a : Degrees) : ℂ :=
  let b := spin (left t) s
  let c := spin (opposite (left t)) s
  let u := (a.1-arity b,a.2-arity c)
  if arity b ≤ a.1 ∧ arity c ≤ a.2 then
    (root (M+bars s) (t,a) : ℂ) * (Z u b c / (root M (t,u) : ℂ))
  else 0

def build (M : ℕ) (t : I) (Z : Degrees → Cell) : Wave 4 :=
  fun s => expand (M+bars s) t (amplitudes M t Z s)

theorem build_lift {M : ℕ} {f : P 4} (hf : Relative 4 M f) (t : I) (Z : Degrees → Cell)
    (hz : ∀ a ∈ grid M, Z a low low = coefficient M t f a) :
    build M t Z ∈ Lifts M f := by
  refine ⟨?_,fun s => expand_relative _ _ _⟩
  have hb : bars (n := 4) (fun _ => false) = 0 := by
    rw [total_bars (left t)]
    rfl
  rw [build,hb,add_zero]
  refine Eq.trans ?_ (reconstruct t hf)
  unfold expand
  refine Finset.sum_congr rfl fun a ha => ?_
  have h (e : Edge) : spin e (fun _ => false) = low := rfl
  have hn := Complex.ofReal_ne_zero.mpr (root_pos M (t,a)).ne'
  simp only [amplitudes,h,show arity low = 0 from rfl,Nat.zero_le,and_self,if_true,
    Nat.sub_zero,Prod.mk.eta,hz a ha,hb,add_zero,mul_div_cancel₀ _ hn]

theorem build_raw {M q r : ℕ} (h : q+r ≤ M+4) (t : I) (Z : Degrees → Cell) (b c : Spin)
    (hb : 2 ≤ q+arity b) (hc : 2 ≤ r+arity c) :
    readCell (left t) M q r (build M t Z) b c =
      if 2 ≤ q ∧ 2 ≤ r then Z (q-2,r-2) b c / (root M (t,q-2,r-2) : ℂ) else 0 := by
  let a := (q+arity b-2,r+arity c-2)
  let s := pattern (left t) b c
  have hs : bars s = arity b + arity c := pattern_bars _ _ _
  have hd : a.2 + (M+4-q-r) + a.1 = M+bars s := by rw [hs]; unfold a; dsimp; omega
  have ha : a ∈ grid (M+bars s) := mem_grid.mpr (by omega)
  rw [readCell,if_pos ⟨hb,hc⟩]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (root_pos (M+bars s) (t,a)).ne')
  rw [← coeff_left t hd,build,expand_coeff t _ ha]
  simp only [amplitudes,a,s,spin_pattern,other_pattern]
  split_ifs <;> first | omega | (rw [mul_zero]) | skip
  all_goals rw [show q+arity b-2-arity b = q-2 by omega,show r+arity c-2-arity c = r-2 by omega]

end
end FQHEResearch.StaticD06
