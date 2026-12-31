import FQHEResearch.ChargedF05ClearRead

/-! The normalized images, including all scalar factors carried by
the two physical pair contractions. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {n k p : ℕ}

def proj (p : ℕ) (q : Chart k 0) : V (n+1) →ₗ[ℂ] V (n+1) :=
  (bridge p (W q) (N q p) (chargedVandermonde^p)).comp
    (LinearMap.mul ℂ (V (n+1)) chargedVandermonde)

theorem proj_eq (p : ℕ) (q : Chart k 0) (F : V (n+1)) :
    proj p q F = raw p (W q) (N q p) F := bridge_raw ..

def amp (p n : ℕ) (q : Chart k 0) := wall (n+1) q ^ (2*p)

def doubleAmp (p n : ℕ) (q : Chart 2 0) :=
  C ((q.w 1-q.w 0)^(4*p+2)) * amp p n q

theorem scale_out {A : Submodule ℂ (Chart k 0 → V n)}
    {a : ℂ} (ha : a ≠ 0) {F : Chart k 0 → V n}
    (h : (fun q => a • F q) ∈ A) : F ∈ A := by
  change a • F ∈ A at h
  simpa only [inv_smul_smul₀ ha] using A.smul_mem a⁻¹ h

theorem bridge_smul (p : ℕ) (H L : V (n+1)) (a : ℂ) :
    bridge p 1 0 H (C a * L) = C a * bridge p 1 0 H L := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul]

theorem proj_one (hp : 1 ≤ p) (f : Uni) (G : V (n+2)) (hG : Sym G) :
    (fun q : Chart 1 0 => amp p n q * (C (f.eval (q.w 0)) * proj p q (pinOne q G)))
      ∈ I1 p n := by
  apply scale_out (scalar_ne hp)
  convert lift_left hp f G hG using 1
  funext q
  congr 1
  have he : oneInput (n:=n) p (q.w 0) = amp p n q * chargedVandermonde^p := by
    rw [oneInput,cross,amp,wall_one]
  rw [map_mul (pinOne q),pinOne_delta,he,bridge_smul,
    mul_assoc (wall _ _),amp,clear_read hp q (by decide) (by decide),proj_eq,mul_left_comm]

def signedAmp (p n : ℕ) (q : Chart 2 0) :=
  C ((q.w 1-q.w 0)^(4*p+1)) * amp p n q

theorem proj_two (hp : 1 ≤ p) (f h : Uni) (G : V (n+3)) (hG : Sym G) :
    (fun q : Chart 2 0 => signedAmp p n q *
      (C (f.eval (q.w 1)*h.eval (q.w 0) - f.eval (q.w 0)*h.eval (q.w 1)) *
        proj p q (pinTwo q G))) ∈ I2 p n := by
  apply scale_out (pow_ne_zero 2 (scalar_ne hp))
  convert lift_right hp f h G hG using 1
  funext q
  congr 1
  have he : twoInput (n:=n) p (q.w 0) (q.w 1) =
      C ((q.w 1-q.w 0)^(4*p)) * (amp p n q * chargedVandermonde^p) := by
    rw [twoInput,cross,cross,amp,wall_two,mul_pow]
  rw [map_mul (pinTwo q),pinTwo_delta,he,bridge_const,bridge_smul,
    mul_assoc (C (q.w 1-q.w 0)),bridge_smul,mul_assoc (wall _ _),signedAmp,amp,
    clear_read hp q (by decide) (by decide),proj_eq,pow_succ _ (4*p),map_mul]
  ring

end FQHEResearch.OrbitalWindow.Mark
