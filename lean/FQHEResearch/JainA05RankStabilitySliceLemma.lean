import FQHEResearch.JainA05RankStabilityOrderedMeasure

/-! Paper I, §11, Lemma (min:slice). The original unnormalized
Jain polynomial at shell n=k+3 has every local degree-t direction
in its span of external monomial slices, for every particle split.
The ordered Euler expansion is finite and its coefficients are
handled directly, without regrouping into partitions. -/

namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02OriginalEq13 JainA01OriginalHamiltonian

variable {k q r p : ℕ}

theorem physicalNative_measured (e : Split (N k) q r) (hp : 1 ≤ p) (t D L : ℕ)
    (hD : D = t+(r+1)-p*(r+1).choose 2) (hL : L = D+1)
    (hn : (p+1)*(r+1)+L+2 ≤ k+3) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, slice t (clear L (separate e (physicalNative k p))) a =
      c • orderedMeasure (k+3) (p*(r+1)+L) q r p t D L a := by
  obtain ⟨c,hc,h⟩ := physicalNative_expanded e hp t
    (show L = t+(r+1)-p*(r+1).choose 2+1 by omega)
  refine ⟨c,hc,fun a => (h a).trans ?_⟩
  exact congrArg (c • ·) (orderedMeasure_eq (n:=k+3) (t:=t) e p (by omega)
    (rfl : p*(r+1)+L = p*(r+1)+L) (by omega) hL a)

/-- The slice lemma for all p≥1, s=r+1, all t≥0, and arbitrary
label splitting. The displayed bound uses truncated natural
subtraction, including the case where the degree slice vanishes. -/
theorem physicalNative_slice (e : Split (N k) q r) (hp : 1 ≤ p) (t : ℕ)
    (hn : (p+1)*(r+1)+(t+(r+1)-p*(r+1).choose 2+1)+2 ≤ k+3) :
    Submodule.span ℂ (Set.range (slice t (separate e (physicalNative k p)))) =
      Ugrade r p t := by
  refine le_antisymm (physicalNative_slice_le e t hp) ?_
  let D := t+(r+1)-p*(r+1).choose 2
  let L := D+1
  have hq : q+1+(r+1) = 2*(k+3) := by
    have h := layout_size e
    unfold N at h
    omega
  obtain ⟨c,hc,he⟩ := physicalNative_measured e hp t D L rfl rfl hn
  rw [← clear_span L t]
  refine le_trans (orderedMeasure_span (D:=D) (L:=L) hp rfl rfl hn hq) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  have hm : slice t (clear L (separate e (physicalNative k p))) a ∈
      Submodule.span ℂ (Set.range (slice t (clear L (separate e (physicalNative k p))))) :=
    Submodule.subset_span ⟨a,rfl⟩
  rw [he] at hm
  have h := Submodule.smul_mem _ c⁻¹ hm
  rw [inv_smul_smul₀ hc] at h
  exact h

theorem physicalNative_slice_eventual (hp : 1 ≤ p) (r t : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ q, ∀ e : Split (N k) q r,
      Submodule.span ℂ (Set.range (slice t (separate e (physicalNative k p)))) =
        Ugrade r p t := by
  refine ⟨(p+1)*(r+1)+(t+(r+1)-p*(r+1).choose 2+1)+2, ?_⟩
  intro k hk q e
  exact physicalNative_slice e hp t (by omega)

end FQHEResearch.JainA05RankStability.Exterior
