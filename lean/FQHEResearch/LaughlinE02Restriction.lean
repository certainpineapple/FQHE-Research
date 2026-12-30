import FQHEResearch.LaughlinE02Coordinates

/-! Enlarging an orbital window. Restricting a Schur expansion to
the smaller window drops exactly the labels outside its rectangle. -/

open Matrix MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {a A L : ℕ} {d : ℤ}

def widenOrb (h : A ≤ L) (x : Orb 2 a A d) : Orb 2 a L d :=
  ⟨x.val, fun i => (x.property.1 i).trans_le h, x.property.2⟩

def widenLabel (h : A ≤ L) (p : Label a A d) : Label a L d := by
  have hw : width 2 a A ≤ width 2 a L := by rw [width_two, width_two]; omega
  exact ⟨p.val, p.property.1.trans hw, p.property.2.1,
    fun i => (p.property.2.2.1 i).trans hw, p.property.2.2.2⟩

theorem widen_injective (h : A ≤ L) : Function.Injective (widenLabel (a := a) (d := d) h) :=
  fun _ _ he => Subtype.ext (congrArg (fun q : Label a L d => q.val) he)

theorem powers_fit (h : A ≤ L) (q : Label a L d) (σ τ : Perm (Fin a))
    (hp : ∀ i, powers q σ τ i < A) : ∃ p : Label a A d, widenLabel h p = q := by
  have hw : 0 ≤ width 2 a A ∧ ∀ i, (q.val i : ℤ) ≤ width 2 a A := by
    rw [width_two]
    cases a with
    | zero => exact ⟨by omega, fun i => Fin.elim0 i⟩
    | succ r =>
      have hm := hp (τ.symm (Fin.last r))
      simp only [powers, cols, Equiv.apply_symm_apply, Fin.val_last] at hm
      refine ⟨by omega, fun i => ?_⟩
      have := q.property.2.1 (Fin.le_last i)
      omega
  exact ⟨⟨q.val, hw.1, q.property.2.1, hw.2, q.property.2.2.2⟩, rfl⟩

theorem schur_outside (h : A ≤ L) (x : Orb 2 a A d) (q : Label a L d)
    (hn : ¬ ∃ p : Label a A d, widenLabel h p = q) :
    schurWindow a L d (widenOrb h x) q = 0 := by
  change coeff (idx x.val) (wave q) = 0
  rw [wave_coeff]
  apply Finset.sum_eq_zero
  intro σ _
  apply Finset.sum_eq_zero
  intro τ _
  exact if_neg (fun he => hn (powers_fit h q σ τ (by rw [he]; exact x.property.1)))

theorem schur_widen (h : A ≤ L) (x : Orb 2 a A d) (p : Label a A d) :
    schurWindow a L d (widenOrb h x) (widenLabel h p) = schurWindow a A d x p := by
  change coeff (idx x.val) (wave (widenLabel h p)) = coeff (idx x.val) (wave p)
  rw [wave_coeff, wave_coeff]
  rfl

theorem restrict_sum (h : A ≤ L) (x : Orb 2 a A d) (f : Label a L d → ℂ) :
    ∑ q, schurWindow a L d (widenOrb h x) q * f q =
      ∑ p, schurWindow a A d x p * f (widenLabel h p) := by
  classical
  simp_rw [← schur_widen h x]
  let g (q : Label a L d) := schurWindow a L d (widenOrb h x) q * f q
  change ∑ q, g q = ∑ p : Label a A d, g (widenLabel h p)
  rw [← Finset.sum_image (widen_injective h).injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro q _ hq
  dsimp only [g]
  rw [schur_outside h x q (by simpa using hq), zero_mul]

end FQHEResearch.Laughlin.Boson
