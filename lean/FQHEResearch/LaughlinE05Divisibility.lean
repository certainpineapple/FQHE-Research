import FQHEResearch.LaughlinE05Kernel
import FQHEResearch.ChargedDeltaFactor

namespace FQHEResearch.LaughlinE05
open MvPolynomial Equiv Finset
open FQHEResearch.LaughlinE04 (P delta deltaAt delta_ne delta_rename)
noncomputable section

variable {a : ℕ}

def Alternates (p : P a) : Prop :=
  ∀ σ : Perm (Fin a), rename σ p = ((Perm.sign σ : ℤ) : ℝ) • p

theorem collapse_dvd (i j : Fin a) (p : P a) :
    X j-X i ∣ p - rename (chargedCollapse i j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    rw [map_mul,rename_X]
    have hx : X j-X i ∣ (X k : P a) - X (chargedCollapse i j k) := by
      by_cases h : k = j <;> simp [chargedCollapse,h]
    rw [show p * X k - rename (chargedCollapse i j) p * X (chargedCollapse i j k) =
        (p-rename (chargedCollapse i j) p) * X k +
          rename (chargedCollapse i j) p * (X k-X (chargedCollapse i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hx _)

theorem collapse_all (p : P a)
    (hp : ∀ i j : Fin a, i < j → rename (chargedCollapse i j) p = 0)
    (s : Finset (Fin a × Fin a)) (hs : ∀ e ∈ s, e.1 < e.2) :
    ∏ e ∈ s, (X e.2-X e.1) ∣ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have he' := hs e (mem_insert_self _ _)
    have hs' : ∀ f ∈ s, f.1 < f.2 := fun f hf => hs f (mem_insert_of_mem hf)
    obtain ⟨q,hq⟩ := ih hs'
    have hz := hp _ _ he'
    rw [hq,map_mul,map_prod] at hz
    have hn : (∏ f ∈ s, rename (chargedCollapse e.1 e.2) (X f.2-X f.1 : P a)) ≠ 0 := by
      apply prod_ne_zero_iff.mpr
      intro f hf
      rw [map_sub,rename_X,rename_X]
      exact sub_ne_zero.mpr (X_injective.ne (chargedCollapse_distinct_pair e f
        he' (hs' f hf) (by rintro rfl; contradiction)).symm)
    have hd := collapse_dvd e.1 e.2 q
    rw [(mul_eq_zero.mp hz).resolve_left hn,sub_zero] at hd
    rw [prod_insert he,hq,mul_comm (X e.2-X e.1)]
    exact mul_dvd_mul_left _ hd

theorem alt_divides {p : P a} (hp : Alternates p) : delta a ∣ p := by
  have hc (i j : Fin a) (h : i < j) : rename (chargedCollapse i j) p = 0 := by
    have he : chargedCollapse i j ∘ swap i j = chargedCollapse i j := by
      funext k
      by_cases hi : k=i
      · subst k; simp [chargedCollapse]
      by_cases hj : k=j
      · subst k; simp [chargedCollapse]
      rw [Function.comp_apply,swap_apply_of_ne_of_ne hi hj]
    have hx := congrArg (rename (chargedCollapse i j) : P a →ₐ[ℝ] P a) (hp (swap i j))
    rw [rename_rename,he,map_smul,Perm.sign_swap h.ne] at hx
    simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_smul] at hx
    have hz : (2 : ℝ) • rename (chargedCollapse i j) p = 0 := by
      rw [two_smul,← sub_neg_eq_add,← hx,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  have h := collapse_all p hc (univ.filter fun e => e.1 < e.2)
    (fun _ he => (mem_filter.mp he).2)
  rw [prod_filter,Fintype.prod_prod_type] at h
  unfold delta deltaAt
  convert h using 2
  dsimp only
  rw [← prod_filter]
  congr 1
  ext j
  simp

end
end FQHEResearch.LaughlinE05
