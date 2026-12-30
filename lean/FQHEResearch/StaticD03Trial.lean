import FQHEResearch.StaticD03Discard
import FQHEResearch.StaticD03Decouple

/-! The exterior vacuum gives an upper-bound trial for each fixed
internal lift. No uniform estimate over all lifts is needed. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

variable {d e : ℕ} {x y : Word 3} {z w : Word 2}

theorem idle_limit (q r : Bool) (u v : Orb) :
    ∃ a, Tendsto (fun N => idle (worldG N) (place N q u) (place N r v)) atTop (𝓝 a) := by
  by_cases h : q = r
  · subst r
    have ht : ContinuousAt (fun t => idle (localG t) u v) 0 := by
      by_cases he : u = v
      · subst v
        simpa only [idle, if_pos rfl, if_true, localG] using normSq_regular u
      · simp only [idle, if_neg he]
        exact continuousAt_const
    exact ⟨_, (ht.tendsto.comp tendsto_one_div_atTop_nhds_zero_nat).congr'
      ((idle_eventual q u v).mono fun _ he => he.symm)⟩
  · refine ⟨0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [place_eventual q u,place_eventual r v] with N hu hv
    have hn : place N q u ≠ place N r v := fun he =>
      h (hu.2.1.symm.trans ((congrArg (left N) he).trans hv.2.1))
    simp [idle,hn]

theorem spectator_limit (x y : Word 3) (z w : Word 2)
    (σ τ : Equiv.Perm Five) (i j k : Five) :
    ∃ a, Tendsto (fun N => other (worldG N) (join N x z ∘ σ) (join N y w ∘ τ) i j k)
      atTop (𝓝 a) := by
  by_cases he : k = i ∨ k = j
  · simp only [other,if_pos he]
    exact ⟨1,tendsto_const_nhds⟩
  simp only [other, if_neg he, Function.comp_apply]
  cases σ k with
  | inl a =>
    cases τ k with
    | inl b => exact idle_limit true true (x a) (y b)
    | inr b => exact idle_limit true false (x a) (w b)
  | inr a =>
    cases τ k with
    | inl b => exact idle_limit false true (z a) (y b)
    | inr b => exact idle_limit false false (z a) (w b)

theorem trial_piece (p : ℕ) (hx : Weight d x) (hz : Weight e z)
    (hy : Weight d y) (hw : Weight e w) (σ τ : Equiv.Perm Five) (i j : Five) :
    Tendsto (fun N => piece (worldG N) (partK p N (d+3) (e+2) false)
      (join N x z ∘ σ) (join N y w ∘ τ) i j) atTop (𝓝 0) := by
  by_cases hi : i = j
  · simp [piece, hi]
  choose c hc using spectator_limit x y z w σ τ i j
  have ht := discard_pair p hx hz hy hw (σ.injective.ne hi) (τ.injective.ne hi)
  have hp := ht.mul (tendsto_finset_prod Finset.univ (fun k _ => hc k))
  rw [zero_mul] at hp
  simp only [piece, if_neg hi]
  exact hp

theorem trial_entry (p : ℕ) (hx : Weight d x) (hz : Weight e z)
    (hy : Weight d y) (hw : Weight e w) :
    Tendsto (fun N => contribution p N (d+3) (e+2) false
      (join N x z) (join N y w)) atTop (𝓝 0) := by
  have ht (σ : Equiv.Perm Five) := (tendsto_finset_sum Finset.univ fun i _ =>
    tendsto_finset_sum Finset.univ fun j _ => trial_piece p hx hz hy hw 1 σ i j).div_const 2
  simp only [contribution,entry,occupation_eq p (labelled_invariant _ _),signedSum]
  have hu := tendsto_finset_sum Finset.univ fun σ _ => (ht σ).const_mul (character p σ)
  simpa only [Finset.sum_const_zero, zero_div, mul_zero, Equiv.Perm.coe_one, Function.comp_id,
    labelled] using hu

end
end FQHEResearch.StaticD03.Sphere