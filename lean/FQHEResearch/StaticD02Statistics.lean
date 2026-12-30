import FQHEResearch.StaticD02Components

/-! The determinant switches exchange statistics in both directions. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def relabel (σ : Perm n) (T : Table n m) : Table n m := fun r => T (r ∘ σ)

def reindex (σ : Perm n) (I : Type*) : (Fin n → I) ≃ (Fin n → I) where
  toFun r := r ∘ σ
  invFun r := r ∘ σ.symm
  left_inv r := by funext i; simp
  right_inv r := by funext i; simp

theorem expand_relabel {R : Type*} [CommRing R] [Algebra ℂ R]
    (T : Table n m) (σ : Perm n) (a b c d : Fin n → R) :
    expand m a b c d (relabel σ T) =
      expand m (a ∘ σ) (b ∘ σ) (c ∘ σ) (d ∘ σ) T := by
  change (∑ r, T (r ∘ σ) • ∏ i, orbital (a i) (b i) (c i) (d i) (r i)) =
    ∑ r, T r • ∏ i, orbital (a (σ i)) (b (σ i)) (c (σ i)) (d (σ i)) (r i)
  apply Fintype.sum_equiv (reindex σ (Label m))
  intro r
  exact congrArg (fun z => T (r ∘ σ) • z)
    (Equiv.prod_comp σ (fun i => orbital (a i) (b i) (c i) (d i) (r i))).symm

theorem delta_swap {R : Type*} [CommRing R] [Algebra ℂ R]
    {i j : Fin (q+1)} (h : i ≠ j) (a b : Fin (q+1) → R) :
    delta (a ∘ Equiv.swap i j) (b ∘ Equiv.swap i j) = -delta a b := by
  unfold delta
  rw [← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro π
  have hs : signC (π * Equiv.swap i j) = -signC π := by
    simp [signC, Equiv.Perm.sign_swap h]
  rw [Equiv.coe_mulRight, hs, neg_smul]
  congr 2
  exact (Equiv.prod_comp (Equiv.swap i j)
    (fun k => a k ^ (q - (π k).val) * b k ^ (π k).val)).symm

theorem relabel_J {i j : Fin (q+1)} (h : i ≠ j) (T : Table (q+1) m) :
    relabel (Equiv.swap i j) (J q m T) = -J q m (relabel (Equiv.swap i j) T) := by
  apply wave_injective
  rw [map_neg, wave, expand_relabel, expand_J, expand_J, expand_relabel,
    delta_swap h]
  ext s
  simp only [ContinuousMap.mul_apply, ContinuousMap.neg_apply, neg_mul]

theorem sector_iff (T : Table n m) : T ∈ sector p n m ↔
    ∀ i j : Fin n, i ≠ j → relabel (Equiv.swap i j) T = (-(-1 : ℂ)^p) • T := by
  constructor
  · exact fun h i j hij => funext fun r => h r i j hij
  · exact fun h r i j hij => congrFun (h i j hij) r

theorem sector_J_iff (T : Table (q+1) m) :
    J q m T ∈ sector (p+1) (q+1) (q+m) ↔ T ∈ sector p (q+1) m := by
  rw [sector_iff, sector_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => ?_
  rw [relabel_J hij, pow_succ, mul_neg_one, neg_neg, neg_eq_iff_eq_neg,
    ← neg_smul, ← map_smul]
  exact (J_injective q m).eq_iff

end
end FQHEResearch.StaticD02
