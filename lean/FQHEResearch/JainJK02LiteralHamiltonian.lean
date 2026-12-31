import FQHEResearch.JainJK02WeightedEnergy
import FQHEResearch.JainJK02NormalizedMultiplet
import FQHEResearch.JainJK02PhysicalKernel

open scoped BigOperators
namespace FQHEResearch.JainJK02LiteralHamiltonian
open JainJK02WeightedEnergy JainJK02WeightedLower JainJK02AngularChannels JainJK02NormalizedMultiplet
open JainJK02PhysicalKernel JainJK02DirectionalAt JainJK02Curve
open JainA06 JainA02PhysicalHilbert JainA02PhysicalH0 JainA02ActualCurve
open JainA02OriginalEq13 JainA02FluxBasis JainActualPartial JainA02RelativeIdeal

noncomputable def literalH {N M : ℕ} (p : ℕ) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ) :
    H N M→ₗ[ℂ]H N M :=
  weightedLower p V + ∑ S:Finset (Fin (N+1)),(g6:ℂ)•onSubset (directionAt p M t) S

theorem literalH_expectation {N M : ℕ} (p : ℕ) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ) (x : H N M) :
    (@inner ℂ _ _ x (literalH p t V g6 x)).re=
      (@inner ℂ _ _ x (weightedLower p V x)).re+
      ∑ S:Finset (Fin (N+1)),g6*‖onSubset (directionAt p M t) S x‖^2 := by
  unfold literalH
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,inner_add_right,
    inner_sum,inner_smul_right,smul_eq_mul,Complex.add_re,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,subset_positive]

theorem subsetAt_zero_iff {N M : ℕ} (p : ℕ) (t : ℂ) (S : Finset (Fin (N+1))) (x : H N M) :
    onSubset (directionAt p M t) S x=0 ↔ QAtT p t S x=0 := by
  unfold onSubset QAtT
  by_cases h : S.card=6
  · rw [dif_pos h,dif_pos h]
    exact directionAt_projector_zero _ p t x
  · simp [h]

theorem literalH_kernel_eq {N M : ℕ} (p : ℕ) (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (hg6 : 0<g6) (x : H N M) :
    literalH p t V g6 x=0 ↔ physicalHAt p t (fun _=>1) g6 x=0 := by
  have h1 : ∀ j:ℕ,2≤j→j≤5→(0:ℝ)<(fun _ : ℕ=>1) j := by intros; norm_num
  rw [physicalHAt_zero_iff p t _ g6 h1 hg6]
  constructor
  · intro hx
    have he:=literalH_expectation p t V g6 x
    rw [hx,inner_zero_right,Complex.zero_re] at he
    have hL : 0≤(@inner ℂ _ _ x (weightedLower p V x)).re := by
      rw [weightedLower_expectation]
      apply Finset.sum_nonneg
      intro S hS
      apply Finset.sum_nonneg
      intro a ha
      have hs:2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
      exact mul_nonneg (hV _ hs.1 hs.2 _ (Finset.mem_range.mp ha)).le (sq_nonneg _)
    have hU (S : Finset (Fin (N+1))) : 0≤g6*‖onSubset (directionAt p M t) S x‖^2 :=
      mul_nonneg hg6.le (sq_nonneg _)
    have hsum : 0≤∑ S:Finset (Fin (N+1)),g6*‖onSubset (directionAt p M t) S x‖^2 :=
      Finset.sum_nonneg (fun S _=>hU S)
    have hL0 : (@inner ℂ _ _ x (weightedLower p V x)).re=0 := by linarith
    have hU0 : (∑ S:Finset (Fin (N+1)),g6*‖onSubset (directionAt p M t) S x‖^2)=0 := by linarith
    refine ⟨(weightedLower_energy_zero_iff p V hV x).mp hL0,?_⟩
    intro S
    apply (subsetAt_zero_iff p t S x).mp
    have hl:=Finset.single_le_sum (fun T (_:T∈Finset.univ)=>hU T) (Finset.mem_univ S)
    rw [hU0] at hl
    have hz:=le_antisymm hl (hU S)
    exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hg6.ne'))
  · rintro ⟨h0,hQ⟩
    unfold literalH
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      (weightedLower_zero_iff p V hV x).mpr h0,zero_add]
    exact Finset.sum_eq_zero (fun S _=>by rw [(subsetAt_zero_iff p t S x).mpr (hQ S),smul_zero])

/-- The genuine independently weighted lower-body Hamiltonian and
literal normalized six-particle descendant multiplet select the
same curve line at every t∈[3,4]. This does not yet identify the
manuscript's rational partial-matching expression with that curve. -/
theorem literalH_curve_line (k p : ℕ) (hp : 0<p) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (V : ℕ→ℕ→ℝ) (g6 : ℝ) (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a)
    (hg6 : 0<g6) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) :
    literalH p (t:ℂ) V g6 (physicalEquiv _ _ f)=0 ↔
      ∃ c:ℂ,f.val=c•particleComplexEquiv (k+2) (curveState k p hp t).val := by
  rw [literalH_kernel_eq p (t:ℂ) V g6 hV hg6]
  have ht0 : (t:ℂ)≠0 := by exact_mod_cast (show t≠0 by linarith)
  have hn : 12*(t:ℂ)-8≠0 := by exact_mod_cast (show 12*t-8≠0 by linarith)
  exact physicalH_curve_line k p hp (t:ℂ) (fun _=>1) g6 ht0 hn (by intros; norm_num) hg6 f hpar

end FQHEResearch.JainJK02LiteralHamiltonian
