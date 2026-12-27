import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Paper I, §12. Transferring a finite family of planar measurements
to the sphere. The unknowns are the entries of all restricted maps
W_M → V_M. In particular the matrices need not be square. -/

open Filter Matrix
open scoped Topology
namespace FQHEResearch.JainA05RankStability

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

section Limit

variable {α I O : Type*} [Fintype I] [Fintype O] {l : Filter α}
  {P : Matrix O I 𝕜} {S : α → Matrix O I 𝕜}

/-- Full column rank at the limit gives full column rank eventually.
Only the test matrices converge. No convergence of the unknowns is needed. -/
theorem eventually_injective
    (h : ∀ i j, Tendsto (fun a => S a i j) l (𝓝 (P i j)))
    (hP : Function.Injective P.mulVec) :
    ∀ᶠ a in l, Function.Injective (S a).mulVec := by
  have hc : Tendsto (fun a => (S a).col) l (𝓝 P.col) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => h i j
  have hi := (Matrix.mulVec_injective_iff.mp hP).eventually
  exact (hc.eventually hi).mono fun _ he => Matrix.mulVec_injective_iff.mpr he

theorem eventually_detects
    (h : ∀ i j, Tendsto (fun a => S a i j) l (𝓝 (P i j)))
    (hP : Function.Injective P.mulVec) :
    ∀ᶠ a in l, ∀ x : I → 𝕜, S a *ᵥ x = 0 → x = 0 := by
  filter_upwards [eventually_injective h hP] with a ha
  exact fun x hx => ha (hx.trans (Matrix.mulVec_zero _).symm)

end Limit

section Descent

variable {K : Type*} [Fintype K] {I O : K → Type*}
  [∀ k, Fintype (I k)] [∀ k, Fintype (O k)]
  {P : (k : K) → Matrix (O k) (I k) 𝕜}
  {S : (k : K) → ℕ → Matrix (O k) (I k) 𝕜}

/-- Take one shell threshold for all body orders, with different input
and output dimensions at each order. -/
theorem common_threshold
    (h : ∀ k i j, Tendsto (fun n => S k n i j) atTop (𝓝 (P k i j)))
    (hP : ∀ k, Function.Injective (P k).mulVec) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k, ∀ x : I k → 𝕜, S k n *ᵥ x = 0 → x = 0 :=
  eventually_atTop.mp (eventually_all.mpr fun k => eventually_detects (h k) (hP k))

/-- The probe need only isolate the highest surviving order. The shell
threshold precedes the universal quantifier on every coefficient vector. -/
theorem descending_threshold [LinearOrder K]
    (h : ∀ k i j, Tendsto (fun n => S k n i j) atTop (𝓝 (P k i j)))
    (hP : ∀ k, Function.Injective (P k).mulVec) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : (k : K) → I k → 𝕜,
      (∀ k, (∀ j, k < j → x j = 0) → S k n *ᵥ x k = 0) → ∀ k, x k = 0 := by
  classical
  obtain ⟨n₀, h₀⟩ := common_threshold h hP
  refine ⟨n₀, fun n hn x hprobe k => ?_⟩
  by_contra hk
  let bad := Finset.univ.filter (fun j => x j ≠ 0)
  have mem (j : K) : j ∈ bad ↔ x j ≠ 0 := by simp [bad]
  have hbad : bad.Nonempty := ⟨k, (mem k).mpr hk⟩
  let m := bad.max' hbad
  have hm : x m ≠ 0 := (mem m).mp (bad.max'_mem hbad)
  have htop (j : K) (hj : m < j) : x j = 0 := by
    by_contra hne
    exact not_le_of_gt hj (Finset.le_max' bad j ((mem j).mpr hne))
  exact hm (h₀ n hn m (x m) (hprobe m htop))

end Descent

end FQHEResearch.JainA05RankStability
