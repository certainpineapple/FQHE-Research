import FQHEResearch.JainA06GraphOrders

/-! §13. The surviving local highest-weight residuals below the three
thresholds span exactly one line in each case. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02GlobalRaise JainA02FiveShiftFactors

variable {n d t u : ℕ} {f g : P n}

theorem SymPeak.subtract (hf : SymPeak f d) (hg : SymPeak g d) (a : ℂ) :
    SymPeak (f - C a*g) d := by
  refine ⟨fun σ => ?_,?_,hf.grade.sub (hg.grade.C_mul a)⟩
  · rw [map_sub,map_mul,rename_C,hf.sym,hg.sym]
  · rw [globalRaise_sub,globalRaise_C_mul,hf.raised,hg.raised,mul_zero,sub_zero]

theorem Clusters.subtract (hf : Clusters f t u) (hg : Clusters g t u) (a : ℂ) :
    Clusters (f - C a*g) t u :=
  fun S o h ho => Ideal.sub_mem _ (hf S o h ho) (Ideal.mul_mem_left _ _ (hg S o h ho))

theorem three_line {f : P 2} (hf : SymPeak f d) (hn : f ≠ 0) (hd : d < 2) :
    d = 0 ∧ ∃ a : ℂ, f = C a * 1 := by
  have h : d = 0 := by
    by_contra hh
    exact hn (no_symmetric_linear hf.raised hf.sym (by simpa only [show d=1 by omega] using hf.grade))
  subst d
  simpa using And.intro (rfl : (0:ℕ) = 0) (homogeneous_constant hf.grade)

theorem four_line {f : P 3} (hf : SymPeak f d) (hn : f ≠ 0) (hd : d < 6)
    (h3 : Clusters f 3 2) : d = 4 ∧ ∃ a : ℂ, f = C a * U4 := by
  have he := (four_form hf hn hd h3).1
  subst d
  have hg : SymPeak U4 4 := graph_peak _
  have hu := (four_form hg U4_ne (by decide) U4_triples).2
  let a := eval ![0,1] (rename pairFour f) / eval ![0,1] (rename pairFour U4)
  refine ⟨rfl,a,sub_eq_zero.mp ?_⟩
  by_contra hx
  apply (four_form (hf.subtract hg a) hx (by decide) (h3.subtract U4_triples a)).2
  unfold a
  rw [map_sub,map_mul,rename_C,map_sub,map_mul,eval_C,div_mul_cancel₀ _ hu,sub_self]

theorem five_line {f : P 4} (hf : SymPeak f d) (hn : f ≠ 0) (hd : d < 11)
    (h3 : Clusters f 3 2) (h4 : Clusters f 4 6) :
    d = 10 ∧ ∃ a : ℂ, f = C a * U5 := by
  obtain ⟨he,_,c,hc⟩ := five_form hf hn hd h3 h4
  subst d
  have hg : SymPeak U5 10 := graph_peak _
  obtain ⟨_,hu,b,hb⟩ := five_form hg U5_ne (by decide) U5_triples U5_quads
  have hb0 : b ≠ 0 := fun h => hu (by rw [hb,h,map_zero,mul_zero])
  refine ⟨rfl,c/b,sub_eq_zero.mp ?_⟩
  by_contra hx
  apply (five_form (hf.subtract hg _) hx hd
    (h3.subtract U5_triples _) (h4.subtract U5_quads _)).2.1
  rw [map_sub,map_mul,rename_C,hc,hb,mul_left_comm,← map_mul,div_mul_cancel₀ _ hb0,sub_self]

end FQHEResearch.JainA06
