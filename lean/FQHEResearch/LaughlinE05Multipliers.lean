import FQHEResearch.LaughlinE05Components

/-! After adjoining the removed variable, the two symmetric multiplier
algebras generate the same tests. We use power sums to change alphabets. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
open FQHEResearch.LaughlinE04 (P ps pw word_cons powers ps_span ps_symm)
noncomputable section

variable {a : ℕ}

theorem sym_by_ps (F : P a →ₗ[ℝ] ℝ) (h : ∀ w, F (ps a w) = 0)
    (q : Sym a) : F q.val = 0 := by
  rw [← sum_homogeneousComponent q.val,map_sum]
  exact sum_eq_zero fun i _ => ps_span (F := F) (fun w _ => h w) (sym_component q i)

theorem power_split (a k : ℕ) :
    powers (X : Fin (a+1) → P (a+1)) k =
      X 0 ^ (k+1) + rename Fin.succ (powers X k) := by
  rw [powers,Fin.sum_univ_succ,powers,map_sum]
  simp only [map_pow,rename_X]

theorem ps_cons (a k : ℕ) (w : List ℕ) :
    ps a (k::w) = powers X k * ps a w := word_cons _ _ _

def powerElem (a k : ℕ) : Sym a :=
  ⟨powers X k,psum_isSymmetric (Fin a) ℝ (k+1)⟩

theorem same_multipliers (F : P (a+1) →ₗ[ℝ] ℝ) :
    (∀ t : ℕ, ∀ p : Sym a, F (X 0 ^ t * rename Fin.succ p.val) = 0) ↔
    (∀ t : ℕ, ∀ p : Sym (a+1), F (X 0 ^ t * p.val) = 0) := by
  constructor
  · intro h t q
    have hw (w : List ℕ) (t : ℕ) (p : Sym a) :
        F (X 0 ^ t * rename Fin.succ p.val * ps (a+1) w) = 0 := by
      induction w generalizing t p with
      | nil => simpa [ps,pw,FQHEResearch.LaughlinE04.word] using h t p
      | cons k w ih =>
        rw [ps_cons,power_split]
        have he : rename Fin.succ (p * powerElem a k).val =
            rename Fin.succ p.val * rename Fin.succ (powers X k) := map_mul _ _ _
        rw [show X 0 ^ t * rename Fin.succ p.val *
            ((X 0 ^ (k+1) + rename Fin.succ (powers X k)) * ps (a+1) w) =
            X 0 ^ (t+(k+1)) * rename Fin.succ p.val * ps (a+1) w +
            X 0 ^ t * rename Fin.succ (p * powerElem a k).val * ps (a+1) w by
              rw [he,pow_add]; ring, map_add,ih,ih,add_zero]
    apply sym_by_ps (F.comp (LinearMap.mul ℝ _ (X 0 ^ t))) _ q
    intro w
    simpa using hw w t 1
  · intro h t q
    have hw (w : List ℕ) (t : ℕ) (p : Sym (a+1)) :
        F (X 0 ^ t * p.val * rename Fin.succ (ps a w)) = 0 := by
      induction w generalizing t p with
      | nil => simpa [ps,pw,FQHEResearch.LaughlinE04.word] using h t p
      | cons k w ih =>
        have he : rename Fin.succ (powers (X : Fin a → P a) k) =
            powers X k - (X 0 : P (a+1)) ^ (k+1) := by rw [power_split,add_sub_cancel_left]
        rw [ps_cons,map_mul (rename (R := ℝ) (@Fin.succ a)),he]
        rw [show X 0 ^ t * p.val * ((powers X k - X 0 ^ (k+1)) * rename Fin.succ (ps a w)) =
            X 0 ^ t * (p * powerElem (a+1) k).val * rename Fin.succ (ps a w) -
            X 0 ^ (t+(k+1)) * p.val * rename Fin.succ (ps a w) by
              rw [pow_add]; simp only [Subalgebra.coe_mul,powerElem]; ring,
            map_sub,ih,ih,sub_self]
    apply sym_by_ps ((F.comp (LinearMap.mul ℝ _ (X 0 ^ t))).comp
      (rename Fin.succ).toLinearMap) _ q
    intro w
    simpa using hw w t 1

end
end FQHEResearch.LaughlinE05
