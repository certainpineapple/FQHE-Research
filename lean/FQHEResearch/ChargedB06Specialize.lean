import FQHEResearch.JainA05LocalKernel
import FQHEResearch.ChargedMvEvalFaithful
import Mathlib.Logic.Equiv.Fintype

/-! Specializing spectator coordinates to scalars preserves the inner
relative clustering conditions and permutation symmetry. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06.Radial
open JainA02RelativeIdeal JainA05LocalKernel

variable {m n : ℕ} (e : Fin (m+1) ↪ Fin (n+1)) (z : Fin (n+1) → ℂ)

noncomputable def select : P n →+* P m :=
  eval₂Hom C (fun i => if h : i ∈ Set.range e then X (e.invOfMemRange ⟨i,h⟩) else C (z i))

theorem select_C (c : ℂ) : select e z (C c) = C c := by simp [select]

theorem select_in (j : Fin (m+1)) : select e z (X (e j)) = X j := by
  simp [select, Function.Embedding.invOfMemRange]

theorem select_out {i : Fin (n+1)} (hi : i ∉ Set.range e) : select e z (X i) = C (z i) := by
  unfold select
  rw [eval₂Hom_X', dif_neg hi]

theorem select_eval (v : P n) : MvPolynomial.eval (z ∘ e) (select e z v) = MvPolynomial.eval z v := by
  induction v using MvPolynomial.induction_on with
  | C c => simp [select_C]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha =>
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp [ha, select_in]
    · simp [ha, select_out _ _ hi]

theorem select_sym (σ : Equiv.Perm (Fin (m+1))) (v : P n) :
    rename σ (select e z v) = select e z (rename (σ.viaFintypeEmbedding e) v) := by
  induction v using MvPolynomial.induction_on with
  | C c => simp [select_C]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i ha =>
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp [ha, select_in]
    · simp [ha, select_out _ _ hi, σ.viaFintypeEmbedding_apply_not_mem_range e hi]

theorem select_relative (S : Finset (Fin (m+1))) (o : Fin (m+1)) {c : ℕ} {v : P n}
    (hv : v ∈ relativeIdeal (e o) (S.map e) c) :
    select e z v ∈ relativeIdeal o S c := by
  unfold relativeIdeal at hv ⊢
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    have he (j : Fin c) : ∃ i : {i // i ∈ S}, e i = (w j).val := by
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp (w j).property
      exact ⟨⟨i,hi⟩,he⟩
    choose u hu using he
    apply Ideal.subset_span
    refine ⟨u,?_⟩
    simp only [relativeGenerator, map_prod, diff, map_sub, ← hu, select_in]
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact Ideal.add_mem _ hv hw
  | smul r v _ hv =>
    rw [smul_eq_mul, map_mul]
    exact Ideal.mul_mem_left _ _ hv

theorem select_residual {v : P n} (hv : Residual v) : Residual (select e z v) := by
  refine ⟨fun σ => by rw [select_sym, hv.sym], ?_, ?_, ?_⟩
  · intro S o hS ho
    exact select_relative e z S o (hv.cluster3 _ _ (by rwa [Finset.card_map])
      (Finset.mem_map.mpr ⟨o,ho,rfl⟩))
  · intro S o hS ho
    exact select_relative e z S o (hv.cluster4 _ _ (by rwa [Finset.card_map])
      (Finset.mem_map.mpr ⟨o,ho,rfl⟩))
  · intro S o hS ho
    exact select_relative e z S o (hv.cluster5 _ _ (by rwa [Finset.card_map])
      (Finset.mem_map.mpr ⟨o,ho,rfl⟩))

end FQHEResearch.ChargedB06.Radial
