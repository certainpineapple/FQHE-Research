import FQHEResearch.ChargedPartialDerivative
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02RelativeIdeal

abbrev P (N : ℕ) := MvPolynomial (Fin (N+1)) ℂ

/-- Relative coordinate difference and its c-fold products
generate the diagonal-order filtration. Every factor shares a
fixed anchor particle o belonging to the chosen cluster. -/
noncomputable def diff {N : ℕ} (o i : Fin (N+1)) : P N := X (R:=ℂ) i-X (R:=ℂ) o

noncomputable def relativeGenerator {N c : ℕ} (o : Fin (N+1)) (S : Finset (Fin (N+1)))
    (w : Fin c→{i // i∈S}) : P N := ∏ j,diff o (w j).val

noncomputable def relativeIdeal {N : ℕ} (o : Fin (N+1)) (S : Finset (Fin (N+1))) (c : ℕ) :
    Ideal (P N) :=
  Ideal.span (Set.range (relativeGenerator (c:=c) o S))

/-- Simultaneous common-particle chart vector field.
a=0,1,2 are raising, Euler, and differential lowering parts. -/
noncomputable def vectorField {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ)
    (f : P N) : P N := ∑ i∈S,(X i)^a*FQHEResearch.chargedPartial i f

theorem vector_add {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (f g : P N) :
    vectorField S a (f+g)=vectorField S a f+vectorField S a g := by
  simp [vectorField,FQHEResearch.chargedPartial_add,mul_add,Finset.sum_add_distrib]

theorem vector_mul {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (f g : P N) :
    vectorField S a (f*g)=vectorField S a f*g+f*vectorField S a g := by
  unfold vectorField
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [FQHEResearch.chargedPartial_mul]
  ring

theorem vector_zero {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) :
    vectorField S a (0:P N)=0 := by
  have h (i : Fin (N+1)) : FQHEResearch.chargedPartial i (0:P N)=0 := by
    simpa using FQHEResearch.chargedPartial_C i 0
  simp [vectorField,h]

theorem partial_sub {N : ℕ} (i : Fin (N+1)) (f g : P N) :
    FQHEResearch.chargedPartial i (f-g)=
      FQHEResearch.chargedPartial i f-FQHEResearch.chargedPartial i g := by
  have h := FQHEResearch.chargedPartial_add i (f-g) g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem vector_X {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ)
    (i : Fin (N+1)) (hi : i∈S) : vectorField S a (X i : P N)=X i^a := by
  classical
  unfold vectorField
  simp only [FQHEResearch.chargedPartial_X]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · exact fun h=>False.elim (h hi)

theorem vector_diff {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ)
    (o i : Fin (N+1)) (ho : o∈S) (hi : i∈S) :
    vectorField S a (diff o i)=X (R:=ℂ) i^a-X (R:=ℂ) o^a := by
  unfold diff vectorField
  simp only [partial_sub,mul_sub,Finset.sum_sub_distrib]
  exact congrArg₂ Sub.sub (vector_X S a i hi) (vector_X S a o ho)

/-- Explicit factor preservation: L_+ annihilates every
relative difference, Euler preserves it, and the lowering
vector field gives (z_i+z_o)(z_i-z_o). -/
theorem vector_diff_factor {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (ha : a≤2)
    (o i : Fin (N+1)) (ho : o∈S) (hi : i∈S) :
    ∃ g : P N,vectorField S a (diff o i)=diff o i*g := by
  rw [vector_diff S a o i ho hi]
  interval_cases a
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp [diff]⟩
  · exact ⟨X i+X o,by unfold diff; ring⟩

/-- Product of c relative differences remains itself times a
polynomial after the actual common-cluster vector field. -/
theorem vector_product_factor {N : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (ha : a≤2)
    (o : Fin (N+1)) (ho : o∈S) {J : Type*} [DecidableEq J]
    (T : Finset J) (w : J→{i // i∈S}) :
    ∃ g : P N,vectorField S a (∏ j∈T,diff o (w j).val)=
      (∏ j∈T,diff o (w j).val)*g := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,?_⟩
    have h (i : Fin (N+1)) : FQHEResearch.chargedPartial i (1:P N)=0 := by
      simpa using FQHEResearch.chargedPartial_C i 1
    simp [vectorField,h]
  | @insert j T hj ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨f,hf⟩ := vector_diff_factor S a ha o (w j).val ho (w j).prop
    refine ⟨f+g,?_⟩
    rw [Finset.prod_insert hj,vector_mul,hf,hg]
    ring

/-- Stable diagonal ideal under all three vector-field parts
of the actual many-particle angular momentum generators. -/
theorem relative_vector_stable {N c : ℕ} (S : Finset (Fin (N+1))) (a : ℕ) (ha : a≤2)
    (o : Fin (N+1)) (ho : o∈S) (f : P N)
    (hf : f∈relativeIdeal o S c) : vectorField S a f∈relativeIdeal o S c := by
  classical
  unfold relativeIdeal at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    obtain ⟨r,hr⟩ := vector_product_factor S a ha o ho Finset.univ w
    change vectorField S a (relativeGenerator o S w)=relativeGenerator o S w*r at hr
    rw [hr,mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w,rfl⟩)
  | zero => rw [vector_zero]; exact Ideal.zero_mem _
  | add f g hf hg hF hG => rw [vector_add]; exact Ideal.add_mem _ hF hG
  | smul r f hf hF =>
    change vectorField S a (r*f)∈_
    rw [vector_mul]
    have hrf := Ideal.mul_mem_left (Ideal.span (Set.range (relativeGenerator (c:=c) o S))) (vectorField S a r) hf
    exact Ideal.add_mem _ hrf (Ideal.mul_mem_left _ _ hF)

/-- Physical chart ladder operators for a spin M/2 LLL
particle cluster. Lowering includes the common polynomial
multiplication term M∑ z_i; z-generator uses the Euler term. -/
noncomputable def clusterRaise {N : ℕ} (S : Finset (Fin (N+1))) (f : P N) : P N :=
  vectorField S 0 f

noncomputable def clusterLower {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (f : P N) : P N :=
  (C (M:ℂ)*(∑ i∈S,X i))*f-vectorField S 2 f

noncomputable def clusterTwiceZ {N : ℕ} (M : ℕ) (S : Finset (Fin (N+1))) (f : P N) : P N :=
  C ((S.card*M:ℕ):ℂ)*f-C 2*vectorField S 1 f

theorem relative_ladder_stable {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (ho : o∈S) (M : ℕ) (f : P N) (hf : f∈relativeIdeal o S c) :
    clusterRaise S f∈relativeIdeal o S c ∧
    clusterLower M S f∈relativeIdeal o S c ∧
    clusterTwiceZ M S f∈relativeIdeal o S c := by
  refine ⟨relative_vector_stable S 0 (by decide) o ho f hf,?_,?_⟩
  · unfold clusterLower
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf) (relative_vector_stable S 2 (by decide) o ho f hf)
  · unfold clusterTwiceZ
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf)
      (Ideal.mul_mem_left _ _ (relative_vector_stable S 1 (by decide) o ho f hf))

end FQHEResearch.JainA02RelativeIdeal
