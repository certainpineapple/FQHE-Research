import FQHEResearch.StaticD03Operator

/-! Exact equality with the operator Schur value for the complex
five-particle coordinate Hamiltonian. This also verifies attainment
when the high block has a kernel. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def reduction (K : Submodule ℂ (E))
    (H : E →ₗ[ℂ] E) (x : E) :=
  StaticD01.energy (StaticD01.schur Kᗮ H) ((Kᗮ).orthogonalProjection x)

theorem reduction_least (K : Submodule ℂ (E)) {H : E →ₗ[ℂ] E}
    (hp : StaticD01.Positive H) (x : E) :
    IsLeast {r : ℝ | ∃ y : E, (Kᗮ).orthogonalProjection y = (Kᗮ).orthogonalProjection x ∧
      StaticD01.energy H y = r} (reduction K H x) :=
  StaticD01.static_minimum Kᗮ hp ((Kᗮ).orthogonalProjection x)

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

abbrev Space (ι κ : Type) [Fintype ι] [Fintype κ] (N d e : ℕ) :=
  CoeffSpace (Labels ι κ N d e)

def freeSpace (N : ℕ) : Submodule ℂ (Space ι κ N d e) where
  carrier := {z | ∀ i, ¬ high (globalWord A B N i) → z i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro c x hx i hi
    change c * x i = 0
    rw [hx i hi, mul_zero]

def bareState (N : ℕ) : Space ι κ N d e := (WithLp.equiv 2 _).symm (bare A B N)

def up (N : ℕ) := ((freeSpace A B N)ᗮ).orthogonalProjection (bareState A B N)

def contactOp (N : ℕ) := coeffOp (fullEntry (l+1) N) (globalWord A B N)

theorem fiber_eq (N : ℕ) (z : Space ι κ N d e) :
    ((freeSpace A B N)ᗮ).orthogonalProjection z = up A B N ↔
    (fun i => z i) ∈ lifts A B N := by
  rw [up, ← sub_eq_zero, ← map_sub, Submodule.orthogonalProjection_eq_zero_iff,
    Submodule.orthogonal_orthogonal, constraints]
  change (∀ i, ¬ high (globalWord A B N i) → z i - bare A B N i = 0) ↔ _
  simp only [sub_eq_zero]

theorem operator_minimum {N : ℕ} (hn : 0 < N) :
    IsLeast (complexEnergy A B N '' lifts A B N)
      (reduction (freeSpace A B N) (contactOp A B N) (bareState A B N)) := by
  have hp : StaticD01.Positive (contactOp A B N) := coeff_positive _ _ (full_psd hn _)
  have hm := reduction_least (freeSpace A B N) hp (bareState A B N)
  constructor
  · obtain ⟨z,hz,he⟩ := hm.1
    rw [contactOp,coeff_energy] at he
    exact ⟨fun i => z i,(fiber_eq A B N z).mp hz,he⟩
  · rintro _ ⟨z,hz,rfl⟩
    let u : Space ι κ N d e := (WithLp.equiv 2 _).symm z
    refine hm.2 ⟨u,(fiber_eq A B N u).mpr hz,?_⟩
    rw [contactOp,coeff_energy]
    rfl

theorem schur_value :
    ∀ᶠ N : ℕ in atTop, sphereEnergy A B N =
      reduction (freeSpace A B N) (contactOp A B N) (bareState A B N) /
        inputNorm A B N := by
  filter_upwards [normalized A B, eventually_gt_atTop 0] with N he hn
  rw [he, minimum, (operator_minimum A B hn).csInf_eq]

end
end FQHEResearch.StaticD03.Sphere