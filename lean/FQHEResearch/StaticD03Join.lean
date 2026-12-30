import FQHEResearch.StaticD03ReverseModes
import FQHEResearch.StaticD03CollectWave

/-! Keep the common holomorphic variable as a new polynomial
indeterminate. Its coefficients retain the full spectator dependence. -/

namespace FQHEResearch.StaticD03.Chart
open Plane Polynomial
noncomputable section

variable {n : ℕ} {i j : Fin (n+1)}

def merge (i j : Fin (n+1)) : P (n+1) →+* Polynomial (P (n+1)) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun r => if r = i ∨ r = j then X else C (MvPolynomial.X r))

theorem merge_scalar (i j : Fin (n+1)) (x : ℝ) :
    merge i j (scalar x) = C (scalar x) := by simp [merge, scalar]

theorem merge_center (i j : Fin (n+1)) : merge i j (center i j) = X := by
  simp [merge, center, offset, JainDifferencePrime.difference]

theorem merge_background (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1)) :
    merge i j (background i j u b) = C (background i j u b) := by
  unfold background
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hj := (Finset.mem_erase.mp hr).1
  have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  have he : merge i j (MvPolynomial.X r) = C (MvPolynomial.X r) := by
    simp [merge, hi, hj]
  simp only [atom, map_mul, merge_scalar, map_pow, he]

theorem other_product (h : i < j) (u : Word (n+1)) (b : Pattern (n+1)) :
    productWave (others ⟨(i,j),h⟩ u) b =
    if b i = false ∧ b j = false then background i j u b else 0 := by
  let e : StaticD01.Pair (n+1) := ⟨(i,j),h⟩
  unfold productWave
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨h.ne.symm, Finset.mem_univ j⟩)]
  change atom i (others e u i) (b i) * (atom j (others e u j) (b j) *
    background i j (others e u) b) = _
  have ht : background i j (others e u) b = background i j u b := background_others e u b
  rw [ht]
  cases hi : b i <;> cases hj : b j <;> simp [atom, e, others, c, coeff, top, side, powers]

theorem merge_one (i j : Fin (n+1)) (u : Word (n+1)) (b : Pattern (n+1))
    (d m : ℕ) (x : ℝ) (q : Powers) :
    (merge i j (scalar x * (if q.bar = d then
      center i j ^ q.z * background i j u b else 0))).coeff m =
      scalar (if q.z = m ∧ q.bar = d then x else 0) * background i j u b := by
  by_cases hd : q.bar = d
  · rw [if_pos hd, map_mul, merge_scalar, map_mul, map_pow, merge_center,
      merge_background, coeff_C_mul, coeff_mul_C, coeff_X_pow]
    by_cases hm : q.z = m
    · simp [hm, hd]
    · simp [hm, hd, Ne.symm hm]
  · simp [hd]

end
end FQHEResearch.StaticD03.Chart

/-! A converse to the row test. Group the spectator words and the
two remaining exponents after reading one holomorphic coefficient. -/

namespace FQHEResearch.StaticD03.Chart
open Plane
noncomputable section

variable {n l k h : ℕ} {ι : Type} [Fintype ι] {i j : Fin (n+1)}

def pick (m d : ℕ) (u : ι → Pair) (x : ι → ℝ) (k h : ℕ) (r : ι × Side) :=
  if (jetMode u k h r).z = m ∧ (jetMode u k h r).bar = d then amplitude u x k h r else 0

theorem recover_wave (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i < j)
    (hz : PairZero l (superpose u x) i j) (hk : k+h < l+1) (m d : ℕ) :
    superpose (fun r : ι × Side => others ⟨(i,j),hij⟩ (u r.1))
      (pick m d (fun r => (u r i, u r j)) x k h) = 0 := by
  funext b
  simp only [superpose, other_product, Pi.zero_apply]
  by_cases hb : b i = false ∧ b j = false
  · have H := readout_of_pair u x hij.ne hz hk b d
    have he := congrArg (fun y => (merge i j y).coeff m) H
    simp only [readout, map_sum, Polynomial.finset_sum_coeff, merge_one, map_zero,
      Polynomial.coeff_zero] at he
    rw [Fintype.sum_prod_type]
    simp only [if_pos hb]
    exact he
  · simp [hb]

theorem recover_pair (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i < j)
    (hz : PairZero l (superpose u x) i j) (hk : k+h < l+1) (m d : ℕ) (v : Word (n+1)) :
    ∑ r, pick m d (fun r => (u r i,u r j))
      (restrict (others ⟨(i,j),hij⟩ ∘ u) x v) k h r = 0 := by
  have H := superpose_kernel _ _ (recover_wave u x hij hz hk m d) v
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) H
  simp only [pick, amplitude, restrict, Function.comp_apply]
  split_ifs <;> simp

theorem norm_of_pick (u : ι → Pair) (x : ι → ℝ) (k h : ℕ)
    (hz : ∀ m d, ∑ r, pick m d u x k h r = 0) : jetNorm u x k h = 0 := by
  rw [jetNorm, gaussian_zero_iff _ (jetMode_bar u k h)]
  intro a b
  let t : Mode := (a,b)
  by_cases ht : ∃ i, mode (jetMode u k h i) = t
  · obtain ⟨i,hi⟩ := ht
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
      (hz (jetMode u k h i).z (jetMode u k h i).bar)
    have he : (mode ∘ jetMode u k h) r = (a,b) ↔
        (jetMode u k h r).z = (jetMode u k h i).z ∧ (jetMode u k h r).bar = (jetMode u k h i).bar := by
      change mode _ = t ↔ _
      rw [← hi]
      constructor
      · intro H
        have H' := congrArg recover H
        rw [recover_mode (jetMode_bar _ _ _ _), recover_mode (jetMode_bar _ _ _ _)] at H'
        rw [H']
        exact ⟨rfl,rfl⟩
      · rintro ⟨hz,hb⟩
        simp only [mode, hz, hb]
    simp only [pick, he]
  · exact Finset.sum_eq_zero fun i _ => if_neg fun H => ht ⟨i,H⟩

theorem row_of_pair (u : ι → Word (n+1)) (x : ι → ℝ) (hij : i < j)
    (hz : PairZero l (superpose u x) i j) (v : Word (n+1)) :
    row (l+1) u x ⟨(i,j),hij⟩ v = 0 :=
  (contact_kernel _ _ _).mpr fun k h hk => norm_of_pick _ _ k h fun m d =>
    recover_pair u x hij hz hk m d v

end
end FQHEResearch.StaticD03.Chart