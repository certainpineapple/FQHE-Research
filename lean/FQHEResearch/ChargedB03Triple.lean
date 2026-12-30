import FQHEResearch.ChargedB03Deep

/-! B.25. Three placements, varying the last singleton. Normalized
labels are invariant under reordering and covariant under center
permutations. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02RestrictionOrbit JainA02CompactEq14

variable {k s h : ℕ} {T : RPoly k s} {a b : Fin s → Fin k} {γ : ℝ}

theorem Balanced.permute (B : Balanced h γ T) (ha : ∀ l, occ a l ≤ 2)
    (σ : Equiv.Perm (Fin k)) : rename σ (data T a) = data T (σ ∘ a) := by
  have hb (r) : occ (σ ∘ a) r ≤ 2 := by rw [occ_perm]; exact ha _
  have he := B.toLayer.place_perm a σ
  rw [B.factor ha,B.factor hb,map_mul,denom_perm] at he
  exact mul_left_cancel₀ (denom_ne _) he

theorem Layer.reorder (L : Layer h T) (he : ∀ i, occ a i = occ b i) :
    data T a = data T b := by
  have hc (i) : Fintype.card {t // a t = i} = Fintype.card {t // b t = i} := by
    simp only [Fintype.card_subtype]
    exact he i
  have hd : denom a = denom b := by
    rw [← fiberPermutation_commutes _ _ hc]
    exact Equiv.prod_comp (fiberPermutation _ _ hc) (fun t => weight (b t))
  rw [data,data,hd,L.place_occ he]

def tri (i j r : Fin k) : Fin 3 → Fin k := ![i,j,r]

theorem tri_occ (i j r l : Fin k) :
    occ (tri i j r) l = (if i = l then 1 else 0) + (if j = l then 1 else 0) +
      (if r = l then 1 else 0) := by
  unfold occ marks
  rw [Finset.card_filter,Fin.sum_univ_three]
  rfl

theorem tri_valid {i j : Fin k} (hij : i ≠ j) (r l : Fin k) : occ (tri i j r) l ≤ 2 := by
  rw [tri_occ]
  split_ifs <;> omega

variable {A : RPoly k 3} {i j r : Fin k}

noncomputable def triple (A : RPoly k 3) (i j r : Fin k) := data A (tri i j r)

theorem Balanced.linear (B : Balanced 1 γ A) (hij : i ≠ j) (r l : Fin k) :
    degreeOf l (triple A i j r) ≤ 1 := by
  unfold triple
  by_cases hz : data A (tri i j r) = 0
  · simp [hz]
  have hd := B.degree (tri_valid hij r) hz l
  omega

theorem Balanced.triple_perm (B : Balanced 1 γ A) (hij : i ≠ j) (r : Fin k)
    (σ : Equiv.Perm (Fin k)) :
    rename σ (triple A i j r) = triple A (σ i) (σ j) (σ r) := by
  have e : σ ∘ tri i j r = tri (σ i) (σ j) (σ r) := by
    funext t
    fin_cases t <;> rfl
  rw [triple,triple,B.permute (tri_valid hij r),e]

theorem Balanced.triple_swap (B : Balanced 1 γ A) (hij : i ≠ j) (r : Fin k) :
    rename (Equiv.swap i j) (triple A i j r) = triple A i j (Equiv.swap i j r) := by
  rw [B.triple_perm hij,Equiv.swap_apply_left,Equiv.swap_apply_right]
  apply B.toLayer.reorder
  intro l
  rw [tri_occ,tri_occ,add_comm (if j = l then 1 else 0)]

theorem Balanced.triple_sym (B : Balanced 1 γ A) (hij : i ≠ j) (hjr : j ≠ r) :
    rename (Equiv.swap i r) (triple A i j r) = triple A i j r := by
  rw [B.triple_perm hij,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij.symm hjr]
  apply B.toLayer.reorder
  intro l
  rw [tri_occ,tri_occ]
  omega

theorem Balanced.triple_diag (B : Balanced 1 γ A) (hij : i ≠ j)
    (hir : i ≠ r) (hjr : j ≠ r) :
    rename (collapseAny r i) (triple A i j i) =
      C (γ : ℂ) * rename (collapseAny r i) (triple A i j r) := by
  have he : Function.update (tri i j i) (2 : Fin 3) r = tri i j r := by
    funext t
    fin_cases t <;> simp [tri,Function.update]
  unfold triple
  rw [← he]
  exact B.diagonal (tri_valid hij i) (t:=2) rfl
    (by simp [tri_occ,hij.symm]) (by simp [tri_occ,hir,hjr])

end FQHEResearch.SingleHole
