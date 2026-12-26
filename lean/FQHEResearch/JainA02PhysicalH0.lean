import FQHEResearch.JainA02AngularProjector
import FQHEResearch.JainA02AlgebraicZeroUpper
import Mathlib.Data.Complex.BigOperators

open scoped BigOperators
open Equiv.Perm
namespace FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA02AlgebraicZeroUpper

/-- Actual sphere low-relative-angular-momentum orthogonal
projector, including every highest multiplicity sector. -/
noncomputable def lowProjector {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    H N M→ₗ[ℂ]H N M :=
  (lowRelativeSpan S c).subtype.comp (lowRelativeSpan (M:=M) S c).orthogonalProjection.toLinearMap

theorem lowProjector_zero_iff {N M : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o∈S)
    (c : ℕ) (f : FluxSpace N M) :
    lowProjector S c (physicalEquiv N M f)=0 ↔ f.val∈relativeIdeal o S c := by
  change ((lowRelativeSpan S c).orthogonalProjection (physicalEquiv N M f):H N M)=
    ((0 : lowRelativeSpan (M:=M) S c):H N M) ↔ _
  rw [← Subtype.ext_iff,Submodule.orthogonalProjection_eq_zero_iff,low_orthogonal_eq_relative S o ho,relativeH_mem]

theorem lowProjector_expectation {N M : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (x : H N M) :
    (@inner ℂ _ _ x (lowProjector S c x)).re=‖lowProjector S c x‖^2 := by
  let K:=lowRelativeSpan (M:=M) S c
  let y:=lowProjector S c x
  have hy : y∈K:=(K.orthogonalProjection x).prop
  have hz : x-y∈Kᗮ:=K.sub_orthogonalProjection_mem_orthogonal x
  have h:=(Submodule.mem_orthogonal K (x-y)).mp hz y hy
  have h' : @inner ℂ _ _ (x-y) y=0 := by
    have he:=congrArg (starRingEnd ℂ) h
    simpa only [inner_conj_symm,map_zero] using he
  change (@inner ℂ _ _ x y).re=‖y‖^2
  have he : x=(x-y)+y:=by abel
  conv_lhs => rw [he]
  rw [inner_add_left,h',zero_add]
  rw [inner_self_eq_norm_sq_to_K]
  first
  | exact Complex.ofReal_re (‖y‖ ^ 2)
  | rfl
  | norm_num [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]

def activeClusters (N : ℕ) : Finset (Finset (Fin (N+1))) :=
  Finset.univ.filter (fun S=>2≤S.card ∧ S.card≤5)

def cutoff (p k : ℕ) : ℕ :=
  if k=2 then p-1 else if k=3 then 3*p-1 else if k=4 then 6*p else 10*p+1

/-- The original positive sum Eq12. Every physical subset
with 2≤|S|≤5 appears once, nonexistent clusters are omitted. -/
noncomputable def H0 {N M : ℕ} (p : ℕ) (g : ℕ→ℝ) : H N M→ₗ[ℂ]H N M :=
  ∑ S∈activeClusters N,(g S.card:ℂ)•lowProjector S (cutoff p S.card)

theorem H0_expectation {N M : ℕ} (p : ℕ) (g : ℕ→ℝ) (x : H N M) :
    (@inner ℂ _ _ x (H0 p g x)).re=
      ∑ S∈activeClusters N,g S.card*‖lowProjector S (cutoff p S.card) x‖^2 := by
  unfold H0
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,smul_eq_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,lowProjector_expectation]

/-- Kernel of the literal H0 positive sum is exactly the
intersection of its actual component projector kernels. -/
theorem H0_zero_iff {N M : ℕ} (p : ℕ) (g : ℕ→ℝ)
    (hg : ∀ k,2≤k→k≤5→0<g k) (x : H N M) :
    H0 p g x=0 ↔ ∀ S∈activeClusters N,lowProjector S (cutoff p S.card) x=0 := by
  constructor
  · intro hx S hS
    have he:=H0_expectation p g x
    rw [hx,inner_zero_right,Complex.zero_re] at he
    have hp : ∀ T∈activeClusters N,0≤g T.card*‖lowProjector (M:=M) T (cutoff p T.card) x‖^2 := by
      intro T hT
      have ht:2≤T.card∧T.card≤5:=(Finset.mem_filter.mp hT).2
      exact mul_nonneg (hg _ ht.1 ht.2).le (sq_nonneg _)
    have hle:=Finset.single_le_sum hp hS
    rw [← he] at hle
    have hn:=hp S hS
    have hz := le_antisymm hle hn
    have hs:2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
    exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (hg _ hs.1 hs.2))))
  · intro h
    unfold H0
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    exact Finset.sum_eq_zero (fun S hS=>by rw [h S hS,smul_zero])

/-- Complete physical Eq12 angular kernel/relative-ideal
equivalence for every true finite flux state (statistics
condition is separate, as it should be). -/
theorem H0_relative_iff {N M : ℕ} (p : ℕ) (g : ℕ→ℝ)
    (hg : ∀ k,2≤k→k≤5→0<g k) (f : FluxSpace N M) :
    H0 p g (physicalEquiv N M f)=0 ↔
      ∀ S∈activeClusters N,∀ o∈S,f.val∈relativeIdeal o S (cutoff p S.card) := by
  rw [H0_zero_iff p g hg]
  constructor
  · intro h S hS o ho
    exact (lowProjector_zero_iff S o ho _ f).mp (h S hS)
  · intro h S hS
    have hs:2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
    obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    exact (lowProjector_zero_iff S o ho _ f).mpr (h S hS o ho)

theorem physical_zero_algebraic {N n p : ℕ} (hN : N+1=2*n) (g : ℕ→ℝ)
    (hg : ∀ k,2≤k→k≤5→0<g k) (f : FluxSpace N (p*(2*n-1)+n-2))
    (hparity : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=(((sign σ:ℤ):P N)^(p-1))*f.val)
    (hzero : H0 p g (physicalEquiv _ _ f)=0) : AlgebraicZero n p f.val := by
  have h:=(H0_relative_iff p g hg f).mp hzero
  refine ⟨hN,hparity,f.prop,?_,?_,?_,?_⟩ <;> intro S o hS ho
  all_goals
    have hs : S∈activeClusters N:=by simp [activeClusters,hS]
    simpa [cutoff,hS] using h S hs o ho

end FQHEResearch.JainA02PhysicalH0
