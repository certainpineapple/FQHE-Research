import FQHEResearch.StaticD03World

/-! Parametrize the complex LLL fiber by its real internal lift,
the exterior coefficients and all allowed imaginary directions. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Block Filter Set
noncomputable section

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

def imaginary (N : ℕ) : Set (Labels ι κ N d e → ℝ) :=
  {z | ∀ i ∈ lowest A.words, ∀ j ∈ lowest B.words, z (.inl (i,j)) = 0}

abbrev Free (N : ℕ) := (Outer N (d+3) (e+2) → ℝ) × ↥(imaginary A B N)

def vacuum (N : ℕ) : Free A B N := (0,⟨0,fun _ _ _ _ => rfl⟩)

def realPart (N : ℕ) (x : ι → κ → ℝ) (z : Free A B N) : Labels ι κ N d e → ℝ :=
  Sum.elim (Function.uncurry x) z.1

def decode (N : ℕ) (x : ι → κ → ℝ) (z : Free A B N) (k : Labels ι κ N d e) : ℂ :=
  ⟨realPart A B N x z k, z.2.val k⟩

theorem decode_lift (N : ℕ) (x : ι → κ → ℝ)
    (hx : x ∈ allowed A.localBlock B.localBlock) (z : Free A B N) :
    decode A B N x z ∈ lifts A B N := by
  intro i hi j hj
  exact Complex.ext (hx i hi j hj) (z.2.property i hi j hj)

theorem complete (N : ℕ) (y : Labels ι κ N d e → ℂ) (hy : y ∈ lifts A B N) :
    ∃ x ∈ allowed A.localBlock B.localBlock, ∃ z, decode A B N x z = y := by
  let x := fun i j => (y (.inl (i,j))).re
  have hx : x ∈ allowed A.localBlock B.localBlock :=
    fun i hi j hj => congrArg Complex.re (hy i hi j hj)
  have hz : (fun k => (y k).im) ∈ imaginary A B N :=
    fun i hi j hj => congrArg Complex.im (hy i hi j hj)
  refine ⟨x,hx,⟨fun w => (y (.inr w)).re,⟨_,hz⟩⟩,?_⟩
  funext k
  cases k <;> rfl

def residual (N : ℕ) (x : ι → κ → ℝ) (z : Free A B N) :=
  quad (contribution (l+1) N (d+3) (e+2) true) Subtype.val z.1 +
  quad (contribution (l+1) N (d+3) (e+2) false) (globalWord A B N) (realPart A B N x z) +
  realEnergy A B N z.2.val

theorem residual_nonneg : ∀ᶠ N : ℕ in atTop, ∀ x z, 0 ≤ residual A B N x z := by
  filter_upwards [eventually_gt_atTop 0] with N h x z
  exact add_nonneg (add_nonneg
    (entry_psd h (l+1) (d+3) (e+2) true _ _ _)
    (entry_psd h (l+1) (d+3) (e+2) false _ _ _))
    (full_psd h (l+1) _ _ _)

theorem trial (N : ℕ) (x : ι → κ → ℝ) :
    residual A B N x (vacuum A B N) =
      quad (contribution (l+1) N (d+3) (e+2) false) (inside A B N) (Function.uncurry x) := by
  simp [residual, vacuum, realEnergy, quad, Fintype.sum_sum_type, realPart, globalWord]

end
end FQHEResearch.StaticD03.Sphere