import FQHEResearch.StaticD05AxisOccupiedContactRow
import FQHEResearch.StaticD05ActualInternalContact

/-! Extract the actual normalized fixed-occupation tail from any
common wave. Its internal physical contact is exactly that of the
high-occupation projection, and its residual degree is fixed. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def normalizedOccupiedTail (v : Axis s) (n : ℕ) (f : P s) : P s :=
  C ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ)*axisOccupiedTail v n f

theorem normalized_occupied_tail_vacuum (v : Axis s) (hv : dot v v=1)
    (n : ℕ) (f : P s) : lower v (normalizedOccupiedTail v n f)=0 := by
  rw [normalizedOccupiedTail,C_mul',map_smul,axisOccupiedTail_vacuum v hv,smul_zero]

theorem normalized_occupied_tail_grade (v : Axis s) (n : ℕ)
    {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (normalizedOccupiedTail v n f).IsHomogeneous (d-n) := by
  unfold normalizedOccupiedTail
  simpa only [zero_add] using (isHomogeneous_C (Fin s) _).mul (axisOccupiedTail_grade v n hf)

theorem normalized_occupied_tail_factor (v : Axis s) (n : ℕ) (f : P s) :
    normalizedAxisPower v n * normalizedOccupiedTail v n f=axisOccupiedProject v n f := by
  have hn : (0:ℝ)<Real.sqrt (n.factorial:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)
  have hc : (C (((Real.sqrt (n.factorial:ℝ))⁻¹:ℝ):ℂ) *
      C ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ):P s)=1 := by
    rw [← map_mul,← Complex.ofReal_mul,inv_mul_cancel₀ hn.ne',Complex.ofReal_one,map_one]
  unfold normalizedAxisPower normalizedOccupiedTail axisOccupiedProject
  calc
    _ = (C (((Real.sqrt (n.factorial:ℝ))⁻¹:ℝ):ℂ) *
      C ((Real.sqrt (n.factorial:ℝ):ℝ):ℂ))*
        (linear v^n*axisOccupiedTail v n f) := by ring
    _ = _ := by rw [hc,one_mul]

def normalizedOccupiedWave (v : Axis s) (n : ℕ) (F : Wave s) : Wave s :=
  fun b=>normalizedOccupiedTail v n (F b)

theorem normalized_occupied_wave_degree (v : Axis s) (n M : ℕ)
    {F : Wave s} (hF : Degree (n+M) F) : Degree M (normalizedOccupiedWave v n F) := by
  intro b
  have h := normalized_occupied_tail_grade v n (hF b)
  simpa only [show n+M+bars b-n=M+bars b by omega] using h

theorem normalized_occupied_wave_factor (v : Axis s) (n : ℕ) (F : Wave s) :
    factorWave (normalizedAxisPower v n) (normalizedOccupiedWave v n F)=occupiedWave v n F := by
  funext b
  exact normalized_occupied_tail_factor v n (F b)

theorem normalized_occupied_wave_contact {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) {v : Axis s} (hu : dot v v=1) (hv : v i=v j)
    (n : ℕ) (F : Wave s) :
    contact i j p (occupiedWave v n F)=contact i j p (normalizedOccupiedWave v n F) := by
  rw [← normalized_occupied_wave_factor]
  exact actual_internal_contact_constant hp hne hu hv n _
    (fun b=>normalized_occupied_tail_vacuum v hu n (F b))

end
end FQHEResearch.StaticD05
