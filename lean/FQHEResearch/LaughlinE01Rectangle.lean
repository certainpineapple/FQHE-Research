import FQHEResearch.LaughlinE01Truncation
import FQHEResearch.LaughlinE01Degree
import FQHEResearch.LaughlinE01Alternating

/-! Sorted, shifted coefficients indexed by exactly the desired rectangle. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {s r L : ℕ} {d : ℤ}

def Symmetric (f : P s) : Prop := ∀ σ : Perm (Fin s), rename σ f = f

def shifted (r : ℕ) (q : Exp s) : Exp s := fun j => q j + r * (s-1)

def sample (r : ℕ) {t d : ℤ} (q : Rect s t d) : P s →ₗ[ℂ] ℂ :=
  (lcoeff ℂ (idx (shifted r q.val))).comp (LinearMap.mulLeft ℂ (Δ s ^ (2*r)))

theorem sample_apply (r : ℕ) {t d : ℤ} (q : Rect s t d) (f : P s) :
    sample r q f = coeff (idx (shifted r q.val)) (Δ s ^ (2*r) * f) := rfl

theorem shifted_size (r : ℕ) (q : Exp s) :
    size (shifted r q) = size q + root (2*r) s := by
  simp [size, shifted, Finset.sum_add_distrib, root_even, nsmul_eq_mul]

theorem sorted_read (r : ℕ) (t d : ℤ) (f : P s) (hs : Symmetric f)
    (hz : ∀ q : Rect s t d, sample r q f = 0) (q : Exp s)
    (ht : 0 ≤ t) (hb : ∀ i, (q i : ℤ) ≤ t) (hq : size q = d) :
    coeff (idx (shifted r q)) (Δ s ^ (2*r) * f) = 0 := by
  let σ := Tuple.sort q
  let z : Rect s t d := ⟨q ∘ σ, ht, Tuple.monotone_sort q, fun i => hb (σ i),
    (Equiv.sum_comp σ (fun j => (q j : ℤ))).trans hq⟩
  have e := hz z
  rw [sample_apply] at e
  change coeff (idx (shifted r q ∘ σ)) (Δ s ^ (2*r) * f) = 0 at e
  rwa [← read_rename, map_mul, rename_even, hs σ] at e

theorem vanish_small (r L : ℕ) (d : ℤ) (f : P s) (hs : Symmetric f)
    (hz : ∀ q : Rect s ((L : ℤ) - ↑(r * (s-1))) d, sample r q f = 0)
    (p : Exp s) (hp : ∀ j, p j + r * (s-1) ≤ L) :
    pairing r L (grade d f) (mono p) = 0 := by
  let q : Exp s := fun j => L - (p j + r * (s-1))
  have hb (i : Fin s) : shifted r q i ≤ L := by
    have := hp i
    simp only [shifted, q]; omega
  have he : p = flip L (shifted r q) := by
    funext i
    have := hp i
    simp only [flip, shifted, q]; omega
  have hg : (Δ s ^ (2*r)).IsHomogeneous (root (2*r) s) := by
    rw [root, mul_comm (2*r)]; exact (delta_grade s).pow _
  rw [he, pairing_apply, top_read _ _ _ hb, grade_mul _ _ hg, grade_coeff,
    size_degree, shifted_size]
  split
  · next h =>
    apply sorted_read r _ d f hs hz
    · by_cases h0 : s = 0
      · simp [h0]
      · have := hp ⟨0, Nat.pos_of_ne_zero h0⟩; omega
    · intro i
      have := hp i
      dsimp [q]; omega
    · omega
  · rfl

theorem vanish_even (hr : 0 < r) (L : ℕ) (d : ℤ) (f : P s) (hs : Symmetric f)
    (hz : ∀ q : Rect s ((L : ℤ) - ↑(r * (s-1))) d, sample r q f = 0)
    (p : P s) : top L (Δ s ^ (2*r) * grade d f * p) = 0 := by
  induction p using poly_induction with
  | hm q =>
    by_cases hb : ∀ i, q i ≤ L
    · apply silent_window hr _ _ q (rfl : size q = size q) hb
      exact fun a _ ha => vanish_small r L d f hs hz a ha
    · exact top_out L _ q hb
  | ha p q hp hq => rw [mul_add, map_add, hp, hq, zero_add]
  | hs c p hp => rw [mul_smul_comm, map_smul, hp, smul_zero]

end FQHEResearch.Laughlin
