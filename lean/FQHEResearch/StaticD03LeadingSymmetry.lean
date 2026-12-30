import FQHEResearch.StaticD03Occupations
import FQHEResearch.StaticD03Frame

/-! Reading the top coefficient of a statistically symmetric wave.
A nonzero term must have a stabilizer with trivial character. -/

namespace FQHEResearch.StaticD03.Chart
open MvPolynomial Plane
noncomputable section

variable {n l d : ℕ} {F : Wave (n+1)}

def read (F : Wave (n+1)) (w : Word (n+1)) : ℂ :=
  MvPolynomial.coeff (powersOf w) (F (profile w))

theorem read_real (hr : RealWave F) (w : Word (n+1)) :
    ((read F w).re : ℂ) = read F w := by
  have he := congrArg (MvPolynomial.coeff (powersOf w)) (hr (profile w))
  rw [coeff_map] at he
  exact Complex.conj_eq_iff_re.mp he

theorem read_swap (hs : Statistics l F) (w : Word (n+1)) {i j : Fin (n+1)}
    (hij : i ≠ j) :
    read F w = (-1 : ℂ)^l * read F (w ∘ Equiv.swap i j) := by
  let σ := Equiv.swap i j
  have he : Finsupp.embDomain σ.toEmbedding (powersOf w) = powersOf (w ∘ σ) := by
    ext a
    obtain ⟨k,rfl⟩ := σ.surjective a
    rw [show σ k = σ.toEmbedding k from rfl, Finsupp.embDomain_apply]
    simp [powersOf_apply, σ]
  have hr := coeff_rename_embDomain σ.toEmbedding (F (profile w)) (powersOf w)
  rw [he] at hr
  change MvPolynomial.coeff _ (rename (Equiv.swap i j) (F (profile w))) = _ at hr
  rw [hs i j hij, ← map_one (C : ℂ →+* P (n+1)), ← map_neg, ← map_pow,
    coeff_C_mul] at hr
  exact hr.symm

theorem read_perm (hs : Statistics l F) (w : Word (n+1)) (σ : Equiv.Perm (Fin (n+1))) :
    read F w = (exchange (l+1) σ : ℂ) * read F (w ∘ σ) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp [exchange]
  | mul_swap τ i j hij ih =>
    rw [exchange_swap hij, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, mul_assoc]
    exact ih.trans (congrArg ((exchange (l+1) τ : ℂ) * ·) (read_swap hs _ hij))

theorem read_eligible (hs : Statistics l F) (hd : Degree d F) (w : Word (n+1))
    (hw : read F w ≠ 0) : Eligible l d w := by
  constructor
  · have he : (powersOf w).degree = d + bars (profile w) :=
      by_contra fun hn => hw ((hd _).coeff_eq_zero hn)
    rw [Finsupp.degree, Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
      not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi))] at he
    simpa only [powersOf_apply] using he
  · intro σ hσ
    have he := read_perm hs w σ
    rw [hσ] at he
    exact Complex.ofReal_injective ((mul_right_cancel₀ hw
      (he.symm.trans (one_mul _).symm)).trans Complex.ofReal_one.symm)

theorem nonzero_word {b : Pattern (n+1)} (hb : F b ≠ 0) :
    ∃ w, profile w = b ∧ read F w ≠ 0 := by
  by_contra! he
  apply hb
  ext m
  let w : Word (n+1) := fun i => (b i, m i)
  have hm : powersOf w = m := by ext; simp [powersOf_apply, w]
  have H := he w rfl
  rw [read, hm] at H
  exact H.trans (coeff_zero _).symm

end
end FQHEResearch.StaticD03.Chart