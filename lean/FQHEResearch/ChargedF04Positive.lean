import FQHEResearch.ChargedF04Support

/-! Paper IV, P.1–P.3. Nonnegative Hermitian quadratic forms are
described by their diagonal values. The parallelogram law and complex
homogeneity suffice. Spectator monomial norms may be any positive weights. -/

namespace FQHEResearch.ParticleSupport
open JainA05RankStability.Exterior JainA02RelativeIdeal

variable {n u r : ℕ}

structure Positive (r : ℕ) where
  value : P r → ℝ
  nonneg : ∀ f, 0 ≤ value f
  parallelogram : ∀ f g, value (f+g) + value (f-g) = 2*value f + 2*value g
  scale : ∀ (c : ℂ) f, value (c • f) = Complex.normSq c * value f

theorem Positive.zero (A : Positive r) : A.value 0 = 0 := by
  simpa using A.scale 0 0

noncomputable def Positive.null (A : Positive r) : Submodule ℂ (P r) where
  carrier := {f | A.value f = 0}
  zero_mem' := A.zero
  add_mem' := by
    intro f g hf hg
    change A.value f = 0 at hf
    change A.value g = 0 at hg
    change A.value (f+g) = 0
    have he := A.parallelogram f g
    rw [hf,hg] at he
    linarith [A.nonneg (f+g),A.nonneg (f-g)]
  smul_mem' := by
    intro c f hf
    change A.value f = 0 at hf
    change A.value (c • f) = 0
    rw [A.scale,hf,mul_zero]

structure LocalTerm (n : ℕ) where
  outside : ℕ
  inside : ℕ
  split : Split n outside inside
  form : Positive inside
  weight : Exp outside → ℝ
  pos : ∀ d, 0 < weight d

/-- The matrix element of identity on the outside is diagonal
in the monomial basis. Only finitely many spectator exponents occur. -/
noncomputable def LocalTerm.energy (T : LocalTerm n) (f : P n) : ℝ :=
  ∑ d ∈ (separate T.split f).support,
    T.weight d * T.form.value (coefficient T.split d f)

theorem LocalTerm.nonneg (T : LocalTerm n) (f : P n) : 0 ≤ T.energy f :=
  Finset.sum_nonneg fun d _ => mul_nonneg (T.pos d).le (T.form.nonneg _)

theorem LocalTerm.zero_iff (T : LocalTerm n) (f : P n) :
    T.energy f = 0 ↔ ∀ d, coefficient T.split d f ∈ T.form.null := by
  rw [energy,Finset.sum_eq_zero_iff_of_nonneg
    (fun d _ => mul_nonneg (T.pos d).le (T.form.nonneg _))]
  constructor
  · intro h d
    by_cases hd : d ∈ (separate T.split f).support
    · exact (mul_eq_zero.mp (h d hd)).resolve_left (T.pos d).ne'
    · have hz : coefficient T.split d f = 0 :=
        not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hd)
      rw [hz]
      exact T.form.null.zero_mem
  · intro h d _
    exact mul_eq_zero_of_right _ (h d)

theorem LocalTerm.annihilates_iff (T : LocalTerm n) (S : Submodule ℂ (P n)) :
    (∀ f ∈ S, T.energy f = 0) ↔ support T.split S ≤ T.form.null := by
  simp only [support_le, T.zero_iff]

end FQHEResearch.ParticleSupport
