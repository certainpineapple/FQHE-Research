import FQHEResearch.StaticD04AxisVacuum
import FQHEResearch.StaticD04Overlap

/-! Exact fixed-occupation orthogonal projection from one vacuum map
and the already verified guiding-center annihilation algebra. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial StaticD07
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {s : ℕ}

theorem axisVacuum_smul (v : Axis s) (c : ℂ) (f : P s) :
    axisVacuum v (c • f)=c • axisVacuum v f := by
  rw [← C_mul',map_mul,axisVacuum_C,C_mul']

def axisOccupiedTail (v : Axis s) (n : ℕ) (f : P s) : P s :=
  ((n.factorial:ℂ)⁻¹) • axisVacuum v (fall v n f)

def axisOccupiedProject (v : Axis s) (n : ℕ) (f : P s) : P s :=
  linear v^n * axisOccupiedTail v n f

theorem axisOccupiedTail_vacuum (v : Axis s) (hv : dot v v=1) (n : ℕ) (f : P s) :
    lower v (axisOccupiedTail v n f)=0 := by
  simp only [axisOccupiedTail,map_smul,axisVacuum_lower v hv,smul_zero]

theorem axisOccupiedTail_grade (v : Axis s) (n : ℕ) {d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (axisOccupiedTail v n f).IsHomogeneous (d-n) := by
  unfold axisOccupiedTail
  rw [← C_mul']
  simpa only [zero_add] using
    (isHomogeneous_C (Fin s) ((n.factorial:ℂ)⁻¹)).mul
      (axisVacuum_grade v (fall_grade v n hf))

theorem axisOccupiedProject_grade (v : Axis s) (n : ℕ) {d : ℕ} {f : P s}
    (hn : n≤d) (hf : f.IsHomogeneous d) :
    (axisOccupiedProject v n f).IsHomogeneous d := by
  unfold axisOccupiedProject
  have h := ((linear_grade v).pow n).mul (axisOccupiedTail_grade v n hf)
  simpa only [mul_one,one_mul,Nat.add_sub_of_le hn] using h

/-- A fixed occupation input is unchanged by the actual projection. -/
theorem axisOccupiedProject_of_occupied (v : Axis s) (hv : dot v v=1)
    (n : ℕ) {g : P s} (hg : lower v g=0) :
    axisOccupiedProject v n (linear v^n*g)=linear v^n*g := by
  unfold axisOccupiedProject axisOccupiedTail
  rw [fall_occupied hv n hg,axisVacuum_smul,axisVacuum_of_lower_zero v hv hg,
    smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_smul]

theorem axisOccupiedProject_idem (v : Axis s) (hv : dot v v=1) (n : ℕ) (f : P s) :
    axisOccupiedProject v n (axisOccupiedProject v n f)=axisOccupiedProject v n f :=
  axisOccupiedProject_of_occupied v hv n (axisOccupiedTail_vacuum v hv n f)

/-- All inner products against the exact occupied subspace are
preserved. This is an orthogonal projection, not merely a factor map. -/
theorem axisOccupiedProject_inner (v : Axis s) (hv : dot v v=1)
    (n : ℕ) (f : P s) {g : P s} (hg : lower v g=0) :
    ⟪linear v^n*g,f⟫_ℂ=⟪linear v^n*g,axisOccupiedProject v n f⟫_ℂ := by
  calc
    _ = ⟪g,fall v n f⟫_ℂ := fall_adjoint v n g f
    _ = ⟪g,axisVacuum v (fall v n f)⟫_ℂ := axisVacuum_inner_right v _ hg
    _ = _ := by
      rw [axisOccupiedProject,fall_adjoint,
        fall_occupied hv n (axisOccupiedTail_vacuum v hv n f)]
      unfold axisOccupiedTail
      rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),one_smul]

theorem axisOccupiedProject_inner_self (v : Axis s) (hv : dot v v=1) (n : ℕ) (f : P s) :
    ⟪axisOccupiedProject v n f,f⟫_ℂ=⟪axisOccupiedProject v n f,axisOccupiedProject v n f⟫_ℂ :=
  axisOccupiedProject_inner v hv n f (axisOccupiedTail_vacuum v hv n f)

def axisOccupiedProjectLinear (v : Axis s) (n : ℕ) : P s →ₗ[ℂ] P s where
  toFun := axisOccupiedProject v n
  map_add' f g := by simp [axisOccupiedProject,axisOccupiedTail,map_add,smul_add,mul_add]
  map_smul' c f := by
    simp only [axisOccupiedProject,axisOccupiedTail,map_smul,axisVacuum_smul,
      smul_comm ((n.factorial:ℂ)⁻¹) c,mul_smul_comm,RingHom.id_apply]

/-- D.19 first-line bound on projections of an arbitrary physical
homogeneous polynomial. The residual degree is exactly d−n; the
actual overlap theorem applies to the two tails. -/
theorem axisOccupiedProject_overlap {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    {d n D : ℕ} {ρ : ℝ} (hρ : |dot u v|≤ρ)
    (hd : d-n≤D) (hn : D≤n) {f g : P s}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d) :
    ‖⟪axisOccupiedProject u n f,axisOccupiedProject v n g⟫_ℂ‖ ≤
      eta ρ D n*(‖axisOccupiedProject u n f‖*‖axisOccupiedProject v n g‖) := by
  exact overlap hu hv
    (axisOccupiedTail_grade u n hf) (axisOccupiedTail_grade v n hg)
    (axisOccupiedTail_vacuum u hu n f) (axisOccupiedTail_vacuum v hv n g)
    hρ hd hn

end
end FQHEResearch.StaticD04
