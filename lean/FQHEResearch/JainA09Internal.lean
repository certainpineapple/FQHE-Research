import FQHEResearch.JainA09Invariant
import FQHEResearch.JainA02PhysicalH0

/-! Paper I, §27. Rotating a larger set preserves the local
diagonal ideal of any subset contained in it. -/

open MvPolynomial
namespace FQHEResearch.JainA09Internal
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA09Invariant

variable {N M c : ℕ} {S T : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem nested_vector (hT : T ⊆ S) (ho : o ∈ T) (a : ℕ) (ha : a ≤ 2)
    (f : P N) (hf : f ∈ relativeIdeal o T c) :
    vectorField S a f ∈ relativeIdeal o T c := by
  unfold relativeIdeal at hf ⊢
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    let u : Fin c → {i // i ∈ S} := fun i => ⟨(w i).val,hT (w i).prop⟩
    obtain ⟨r,hr⟩ := vector_product_factor S a ha o (hT ho) Finset.univ u
    change vectorField S a (relativeGenerator o T w) = relativeGenerator o T w * r at hr
    rw [hr,mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w,rfl⟩)
  | zero => rw [vector_zero]; exact Ideal.zero_mem _
  | add f g _ _ hF hG => rw [vector_add]; exact Ideal.add_mem _ hF hG
  | smul r f hf hF =>
    change vectorField S a (r*f) ∈ _
    rw [vector_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hf) (Ideal.mul_mem_left _ _ hF)

theorem nested_invariant (hT : T ⊆ S) (ho : o ∈ T) (c : ℕ) :
    Invariant S (relativeH (M:=M) T o c) := by
  constructor <;> intro x hx <;>
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x <;>
    rw [transport_apply,relativeH_mem] <;> rw [relativeH_mem] at hx
  · exact nested_vector hT ho 0 (by decide) f.val hx
  · change clusterLower M S f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx) (nested_vector hT ho 2 (by decide) f.val hx)
  · change clusterTwiceZ M S f.val ∈ _
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hx)
      (Ideal.mul_mem_left _ _ (nested_vector hT ho 1 (by decide) f.val hx))

noncomputable def internal (S : Finset (Fin (N+1))) (p : ℕ) : Submodule ℂ (H N M) :=
  ⨅ T ∈ activeClusters N, ⨅ _ : T ⊆ S, ⨅ o ∈ T, relativeH T o (cutoff p T.card)

theorem internal_mem (S : Finset (Fin (N+1))) (p : ℕ) (x : H N M) :
    x ∈ internal S p ↔ ∀ T ∈ activeClusters N, T ⊆ S → ∀ o ∈ T,
      x ∈ relativeH T o (cutoff p T.card) := by
  simp only [internal,Submodule.mem_iInf]

theorem internal_invariant (S : Finset (Fin (N+1))) (p : ℕ) :
    Invariant S (internal (M:=M) S p) := by
  constructor <;> intro x hx <;> rw [internal_mem] at hx ⊢ <;> intro T ht hT o ho
  · exact (nested_invariant hT ho _).raise x (hx T ht hT o ho)
  · exact (nested_invariant hT ho _).lower x (hx T ht hT o ho)
  · exact (nested_invariant hT ho _).height x (hx T ht hT o ho)

theorem H0_internal (p : ℕ) (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace N M) :
    H0 p g (physicalEquiv _ _ f) = 0 ↔ physicalEquiv _ _ f ∈ internal Finset.univ p := by
  rw [H0_relative_iff p g hg,internal_mem]
  simp only [Finset.subset_univ,forall_const,relativeH_mem]

theorem internal_mono (h : T ⊆ S) (p : ℕ) : internal (M:=M) S p ≤ internal T p := by
  intro x hx
  rw [internal_mem] at hx ⊢
  exact fun U hu hut => hx U hu (hut.trans h)

end FQHEResearch.JainA09Internal
