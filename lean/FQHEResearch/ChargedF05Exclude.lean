import FQHEResearch.ChargedF05ReadSeed

/-! W.5, first half. This argument only needs positivity of the
symmetric factor at a double pair, avoiding a normalization count. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowPermutation

variable {n p : ℕ}

theorem neg_Q_pos {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1)) (i : Fin (n+1)) :
    realPos (-value x (Q i)) := by
  rw [Q_value]
  exact ⟨-(x i * (x i-1)),neg_pos.mpr
    (mul_neg_of_pos_of_neg (hx.1 i).1 (sub_neg.mpr (hx.1 i).2)),by push_cast; rfl⟩

theorem input_pos (p : ℕ) {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1)) :
    realPos (value x (input p)) := by
  simp only [input,value,map_mul,map_pow,map_prod,chargedVandermonde]
  apply realPos.mul
  · refine realPos.prod _ _ (fun i _ => ?_)
    have h := (neg_Q_pos hx i).pow (2*p)
    rw [(even_two_mul p).neg_pow] at h
    simpa only [Q,value,map_mul] using h
  · apply realPos.pow
    refine realPos.prod _ _ (fun e he => ?_)
    exact ⟨x e.2-x e.1,sub_pos.mpr (hx.2 (Finset.mem_filter.mp he).2),
      by simp [chargedDifference]⟩

theorem common_pos (hp : 2 ≤ p) {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1)) :
    realPos ((-1 : ℂ)^(n+1) * value x (common n p)) := by
  rw [common,block,← Fin.prod_univ_def,value,map_prod]
  have he : (-1 : ℂ)^(n+1) = ∏ _ : Fin (n+1), (-1 : ℂ) := by simp
  rw [he,← Finset.prod_mul_distrib]
  refine realPos.prod _ _ (fun i _ => ?_)
  have h := (neg_Q_pos hx i).pow (2*p-1)
  have ho : Odd (2*p-1) := ⟨p-1,by omega⟩
  rw [ho.neg_pow] at h
  rw [neg_one_mul,map_pow]
  exact h

theorem omega_out (n : ℕ) (hp : 2 ≤ p) :
    OrderJump.omega (n+2) p ∉ U (n+4) p := by
  intro h
  obtain ⟨F,hz,he⟩ := read_mass hp h (omega_target (n+2) p)
  rw [OrderJump.omega,← charged_eq_Delta,read_seed] at he
  let s := (-1 : ℂ)^(n+1)
  have hz' : mass n hp (s • F) = 0 := by rw [map_smul,hz,smul_zero]
  refine mass_pos hp (s • F) (fun x hx => ?_) hz'
  apply (common_pos hp hx).cancel
  have hs : s*s = 1 := by rw [← mul_pow]; simp
  have hh : s * value x (common n p) * value x (s • F) =
      value x (common n p * F) := by
    simp only [value,smul_eq_C_mul,map_mul,eval_C]
    rw [mul_mul_mul_comm,hs,one_mul]
  rw [show (-1 : ℂ)^(n+1) = s from rfl,hh,← he]
  have hfac : realPos ((p-1).factorial : ℂ) :=
    ⟨(p-1).factorial,by exact_mod_cast Nat.factorial_pos _,by simp⟩
  simp only [value,smul_eq_C_mul,map_mul,eval_C]
  exact hfac.mul (hfac.mul ((input_pos _ hx).mul (merge_pos hx)))

end FQHEResearch.OrbitalWindow
