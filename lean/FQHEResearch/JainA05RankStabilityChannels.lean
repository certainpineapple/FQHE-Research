import FQHEResearch.JainA05RankStabilityDescendants
import FQHEResearch.JainA05RankStabilityHighest
import Mathlib.Analysis.Complex.Basic

/-! Paper I, §12. From the planar probe identity to vanishing of
the entire family of restricted spherical channels at one body order. -/

open MvPolynomial Matrix
namespace FQHEResearch.JainA05RankStability

variable {k : ℕ} {M : Type*} {V W : M → Type*}

/-- All entries of the maps A_M : W_M → V_M. -/
def entries (A : ∀ m, Matrix (V m) (W m) ℂ) (j : Σ m, V m × W m) : ℂ :=
  A j.1 j.2.1 j.2.2

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype M] [∀ m, Fintype (V m)] [∀ m, Fintype (W m)]

/-- B j inserts entry j in every copy on which the rotation scalar acts.
The same coefficient is used on all such descendants. -/
noncomputable def channelMatrix (B : (Σ m, V m × W m) → Matrix Y X ℂ)
    (A : ∀ m, Matrix (V m) (W m) ℂ) : Matrix Y X ℂ :=
  ∑ j, entries A j • B j

/-- Assume the planar probe identity obtained by Hermite interpolation.
Then a fixed finite set of centres tests all columns simultaneously on
every large sphere. Unknowns may depend on the shell without any bounds. -/
theorem channel_threshold (hk : 2 ≤ k+1) (p : ℕ)
    (P : ∀ m, (V m → ℂ) →ₗ[ℂ] MvPolynomial (Fin (k+1)) ℂ)
    (hP : ∀ m, Function.Injective (P m)) (ht : ∀ m x, (∑ i, chargedPartial i (P m x)) = 0)
    (outFrame : Frame Y ℂ) (inFrame : Frame X ℂ)
    (hout : IsUnit outFrame.plane) (hin : IsUnit inFrame.plane)
    (B : (Σ m, V m × W m) → Matrix Y X ℂ)
    (probe : ∀ m, W m → {w : Fin (k+1) → ℂ // Regular w} → Matrix Y X ℂ →ₗ[ℂ] ℂ)
    (hprobe : ∀ m b w, ∃ c : ℂ, c ≠ 0 ∧ ∀ A : ∀ m, Matrix (V m) (W m) ℂ,
      probe m b w (outFrame.plane * channelMatrix B A * inFrame.plane⁻¹) =
        c * eval w.val (P m ((A m).col b))) :
    ∃ (s : Finset {w : Fin (k+1) → ℂ // Regular w}) (n₀ : ℕ), ∀ n ≥ n₀,
      let Nφ := p*(2*n-1)+n-2
      IsUnit (outFrame.sphere Nφ) ∧ IsUnit (inFrame.sphere Nφ) ∧
      ∀ A : ∀ m, Matrix (V m) (W m) ℂ,
        (∀ m b, ∀ w ∈ s, probe m b w
          (outFrame.sphere Nφ * channelMatrix B A * (inFrame.sphere Nφ)⁻¹) = 0) →
          ∀ m, A m = 0 := by
  classical
  obtain ⟨s, hs⟩ := finite_channel_tests hk P hP fun m x => invariant_of_raising (ht m x)
  let L : Matrix Y X ℂ →ₗ[ℂ] ((Σ m, W m × ↥s) → ℂ) :=
    LinearMap.pi fun r => probe r.1 r.2.1 r.2.2.val
  have hsep (x : (Σ m, V m × W m) → ℂ)
      (hx : L (outFrame.plane * (∑ j, x j • B j) * inFrame.plane⁻¹) = 0) : x = 0 := by
    let A (m : M) : Matrix (V m) (W m) ℂ := Matrix.of fun i b => x ⟨m,i,b⟩
    have hz (m : M) (b : W m) (w : {w : Fin (k+1) → ℂ // Regular w}) (hw : w ∈ s) :
        eval w.val (P m ((A m).col b)) = 0 := by
      have eq := congrFun hx ⟨m,b,⟨w,hw⟩⟩
      change probe m b w (outFrame.plane * channelMatrix B A * inFrame.plane⁻¹) = 0 at eq
      obtain ⟨c, hc, he⟩ := hprobe m b w
      rw [he] at eq
      exact (mul_eq_zero.mp eq).resolve_left hc
    have hA := hs W A hz
    funext j
    exact congrFun (congrFun (hA j.1) j.2.1) j.2.2
  obtain ⟨n₀, h₀⟩ := sphere_threshold outFrame inFrame L B p hout hin hsep
  refine ⟨s, n₀, fun n hn => ?_⟩
  obtain ⟨ho, hi, htest⟩ := h₀ n hn
  refine ⟨ho, hi, fun A ha m => ?_⟩
  have hA : entries A = 0 := by
    apply htest
    funext d
    exact ha d.1 d.2.1 d.2.2.val d.2.2.prop
  ext i b
  exact congrFun hA ⟨m,i,b⟩

end FQHEResearch.JainA05RankStability
