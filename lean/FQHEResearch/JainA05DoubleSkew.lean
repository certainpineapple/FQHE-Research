import FQHEResearch.JainA05DoubleGenerators

/-! Paper I, §10. Polynomial generation on the two-pair stratum.
The diagonal ideal identity is proved by antisymmetrizing after
multiplication by x₂−x₁. -/

open MvPolynomial
namespace FQHEResearch.JainA05DoubleSkew
open FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA05FiveFactor
open FQHEResearch.JainA05DoubleImage
open FQHEResearch.JainA05DoubleGenerators
open FQHEResearch.JainA02Eq15MixedFactor

variable {p : ℕ}

noncomputable def flip : Ring3 →ₐ[ℂ] Ring3 := rename (Sum.map (Equiv.swap 0 1) id)

@[simp] theorem flip_x₁ : flip x₁ = x₂ := by simp [flip,x₁,x₂]
@[simp] theorem flip_x₂ : flip x₂ = x₁ := by simp [flip,x₁,x₂]
@[simp] theorem flip_y : flip y = y := by simp [flip,y]
@[simp] theorem flip_quad : flip quad = quad := by simp [quad,mul_comm]
@[simp] theorem flip_lin : flip lin = lin := by
  simp only [lin,map_sub,map_mul,map_ofNat,flip_x₁,flip_x₂,flip_y]
  ring
@[simp] theorem flip_delta : flip δ = -δ := by simp [δ]

theorem coord (i : Index3) :
    (X i : Ring3) = x₁ ∨ X i = x₂ ∨ X i = y := by
  cases i with
  | inl i => fin_cases i <;> simp [x₁,x₂]
  | inr i => fin_cases i; exact Or.inr (Or.inr rfl)

theorem all_skew (hp : 1 ≤ p) {g : Ring3}
    (hg : ∀ i j, g * altPower i j ∈ image p) (F : Ring3) :
    g * (F - flip F) ∈ image p := by
  have h (i j k : ℕ) : g * (F * (x₁^i*x₂^j*y^k) - flip F * (x₂^i*x₁^j*y^k)) ∈ image p := by
    induction F using MvPolynomial.induction_on generalizing i j k with
    | C c =>
      have hc : flip (C c) = C c := by simp [flip]
      rw [hc,← mul_sub,← sub_mul,mul_left_comm]
      rw [← MvPolynomial.smul_eq_C_mul]
      exact (image p).smul_mem c (with_singleton hp hg k i j)
    | add F G hF hG =>
      rw [map_add,add_mul,add_mul,add_sub_add_comm,mul_add]
      exact (image p).add_mem (hF i j k) (hG i j k)
    | mul_X F a hF =>
      rcases coord a with ha | ha | ha
      · rw [ha,map_mul,flip_x₁]
        convert hF (i+1) j k using 1
        ring
      · rw [ha,map_mul,flip_x₂]
        convert hF i (j+1) k using 1
        ring
      · rw [ha,map_mul,flip_y]
        convert hF i j (k+1) using 1
        ring
  simpa using h 0 0 0

noncomputable def diagonal : Ring3 →ₐ[ℂ] Ring3 :=
  rename (collapseCenterPair 0 1 0)

theorem diagonal_difference (T : Ring3) :
    ∃ A B : Ring3, T - diagonal T = (y-x₁)*A + (y-x₂)*B := by
  induction T using MvPolynomial.induction_on with
  | C c => exact ⟨0,0,by simp [diagonal]⟩
  | add F G hF hG =>
    obtain ⟨A,B,h⟩ := hF
    obtain ⟨D,E,h'⟩ := hG
    refine ⟨A+D,B+E,?_⟩
    rw [map_add,add_sub_add_comm,h,h']
    ring
  | mul_X F i hF =>
    obtain ⟨A,B,h⟩ := hF
    have ht : diagonal (X i) = y := by
      rw [diagonal,rename_X]
      have hi : collapseCenterPair 0 1 0 i = Sum.inr 0 := by
        cases i with
        | inl a => fin_cases a <;> decide
        | inr a => fin_cases a; rfl
      rw [hi]
      rfl
    rw [map_mul,ht,show F*X i-diagonal F*y = (F-diagonal F)*y + F*(X i-y) by ring,h]
    rcases coord i with ha | ha | ha
    · exact ⟨A*y-F,B*y,by rw [ha]; ring⟩
    · exact ⟨A*y,B*y-F,by rw [ha]; ring⟩
    · exact ⟨A*y,B*y,by rw [ha]; ring⟩

theorem diagonal_mem (hp : 1 ≤ p) (T : Ring3) (ht : flip T = T)
    (hz : diagonal T = 0) : δ*T ∈ image p := by
  obtain ⟨A,B,h⟩ := diagonal_difference T
  rw [hz,sub_zero] at h
  let F := (y-x₁)*A-(y-x₂)*B
  let G := B-A
  have he : δ*T = lin*F + quad*G + quad*G := by
    rw [h]
    unfold F G δ lin quad
    ring
  have hf := congrArg flip he
  simp only [map_add,map_mul,flip_delta,ht,flip_lin,flip_quad,neg_mul] at hf
  apply scalar_cancel (by norm_num : (2:ℂ) ≠ 0)
  rw [two_smul]
  have h₁ := all_skew hp (lin_mem hp) F
  have h₂ := all_skew hp (quad_mem hp) G
  have h₃ := (image p).add_mem ((image p).add_mem h₁ h₂) h₂
  rw [mul_sub lin F (flip F),mul_sub quad G (flip G),← add_sub_add_comm,
    ← add_sub_add_comm,← he,← hf,sub_neg_eq_add] at h₃
  exact h₃

end FQHEResearch.JainA05DoubleSkew
