import FQHEResearch.LaughlinE05Pairing
import FQHEResearch.LaughlinE04Trace

/-! Reconstruction from the normalized increasing Slater coordinates. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset Equiv
open FQHEResearch.LaughlinE04 (P Expo Fits box Occupation normFactor normFactor_ne)
noncomputable section

variable {L a flux : ℕ}

def amplitudes (a L S flux : ℕ) : State a L →ₗ[ℝ] (Occupation a L S → ℝ) :=
  LinearMap.pi fun e => normFactor flux e.val • test (orbitalTest L e.val)

theorem amplitudes_apply (x : State a L) {S : ℕ} (e : Occupation a L S) :
    amplitudes a L S flux x e = normFactor flux e.val * x.val (orbitalTest L e.val) := rfl

theorem orbital_permute (e : Expo a) (σ : Perm (Fin a)) :
    rename σ (orbitalTest L e) = orbitalTest L (e.mapDomain σ) := by
  rw [orbitalTest,orbitalTest,rename_monomial]
  apply congrArg (fun d => monomial d (1 : ℝ))
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  simp [Finsupp.mapDomain_equiv_apply]

theorem orbital_distinct (x : State a L) (e : Expo a)
    (he : x.val (orbitalTest L e) ≠ 0) : Function.Injective e := by
  intro i j hij
  by_contra hn
  have heq : e.mapDomain (swap i j) = e := by
    ext k
    rw [Finsupp.mapDomain_equiv_apply,symm_swap]
    by_cases hi : k = i
    · subst k;simpa using hij.symm
    by_cases hj : k = j
    · subst k;simpa using hij
    rw [swap_apply_of_ne_of_ne hi hj]
  have h := x.property.1 (swap i j) (orbitalTest L e)
  rw [orbital_permute,heq,sgn,Perm.sign_swap hn] at h
  simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul] at h
  apply he
  linarith

theorem samples_zero (hf : L ≤ flux) (x : State a L)
    (h : ∀ S, amplitudes a L S flux x = 0) : x = 0 := by
  apply state_ext
  intro d hd
  let e := box a L - d
  have he : Fits L e := fun i => Nat.sub_le L _
  have heq : monomial d 1 = orbitalTest L e := by
    unfold orbitalTest e
    rw [tsub_tsub_cancel_of_le (show d ≤ box a L from hd)]
  rw [heq]
  by_contra hz
  let σ := Tuple.sort (e : Fin a → ℕ)
  let f := e.mapDomain σ.symm
  have hfe (i) : f i = e (σ i) := by
    unfold f
    rw [Finsupp.mapDomain_equiv_apply,Equiv.symm_symm]
  have hs : StrictMono f := by
    intro i j hij
    rw [hfe,hfe]
    exact lt_of_le_of_ne (Tuple.monotone_sort (e : Fin a → ℕ) hij.le)
      ((orbital_distinct x e hz).ne (σ.injective.ne hij.ne))
  let I : Occupation a L (∑ i, f i) := ⟨f,hs,fun i => by rw [hfe]; exact he _,rfl⟩
  have hh := congrFun (h _) I
  rw [amplitudes_apply] at hh
  have hu : x.val (orbitalTest L f) = 0 := (mul_eq_zero.mp hh).resolve_left (normFactor_ne hf I)
  have hd' := x.property.1 σ.symm (orbitalTest L e)
  rw [orbital_permute,hu] at hd'
  exact hz ((mul_eq_zero.mp hd'.symm).resolve_left
    (left_ne_zero_of_mul (by rw [sgn_sq]; exact one_ne_zero)))

end
end FQHEResearch.LaughlinE05
