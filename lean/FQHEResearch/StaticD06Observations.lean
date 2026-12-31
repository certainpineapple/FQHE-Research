import FQHEResearch.StaticD06Channels
import FQHEResearch.StaticD06RawCoeff

/-! Planar contacts in guiding and cyclotron coordinates.
Use the full labelled space, with q = j+2 so that negative physical
degrees are included. The spectator spin is counted exactly once.
The outgoing polynomial has zero relative occupation of the edge. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four MvPolynomial
noncomputable section

def outgoing (M q : ℕ) (c : Spin) := M + 2 + arity c - q

def component (e : Edge) (q : ℕ) (c b : Spin) : Read :=
  if 2 ≤ q + arity b then
    extract e (q + arity b - 2) ∘ₗ LinearMap.proj (pattern e b c)
  else 0

def outputRow (e : Edge) (q : ℕ) (c : Spin) (i : Channel) : Read :=
  transform q (component e q c) i

theorem output_apply (e : Edge) (q : ℕ) (c : Spin) (i : Channel) (F : Wave 4) :
    outputRow e q c i F = transform q (fun b => component e q c b F) i := by
  exact transform_map (LinearMap.applyₗ (R := ℂ) (M₂ := P 4) F) q (component e q c) i

def oscillatorContact (p M : ℕ) (e : Edge) (F : Wave 4) : ℝ :=
  ∑ q ∈ Finset.range (p+2), ∑ c, ∑ i,
    scale p * jetFactor p q i * fockMass (outgoing M q c) (outputRow e q c i F)

theorem oscillator_nonneg (p M : ℕ) (e : Edge) (F : Wave 4) :
    0 ≤ oscillatorContact p M e F :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (scale_pos _).le (jetFactor_nonneg _ _ _)) (fockMass_nonneg _ _)

theorem component_center (e : Edge) (q : ℕ) (c b : Spin) (F : Wave 4) :
    center e (component e q c b F) = component e q c b F := by
  unfold component
  split
  · rw [LinearMap.comp_apply,extract_eq,map_mul,Four.center_twice,show ∀ z, center e (C z) = C z
      from fun z => rotate_C _ z]
  · simp

theorem output_center (e : Edge) (q : ℕ) (c : Spin) (i : Channel) (F : Wave 4) :
    center e (outputRow e q c i F) = outputRow e q c i F := by
  rw [output_apply]
  change mid e _ = _
  rw [transform_map]
  have h : (fun b => mid e (component e q c b F)) = (fun b => component e q c b F) :=
    funext fun b => component_center e q c b F
  rw [h]

theorem rawCoeff_linear (e : Edge) (n j k : ℕ) :
    ∃ L : P 4 →ₗ[ℂ] ℂ, ∀ f, L f = rawCoeff e n j k f := by
  refine ⟨{ toFun := rawCoeff e n j k, map_add' := rawCoeff_add e n j k, map_smul' := ?_ },fun _ => rfl⟩
  intro z f
  change rawCoeff e n j k (z • f) = z * rawCoeff e n j k f
  rw [← C_mul',rawCoeff_mul]

theorem output_read (e : Edge) (q n k : ℕ) (c : Spin) (i : Channel) (F : Wave 4) :
    rawCoeff e n 0 k (outputRow e q c i F) =
      transform q (fun b => rawCoeff e n 0 k (component e q c b F)) i := by
  obtain ⟨L,hL⟩ := rawCoeff_linear e n 0 k
  rw [output_apply,← hL,transform_map]
  simp only [hL]

end
end FQHEResearch.StaticD06
