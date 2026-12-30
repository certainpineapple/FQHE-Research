import FQHEResearch.LaughlinE05States

namespace FQHEResearch.LaughlinE05
open MvPolynomial Equiv Finset
open FQHEResearch.LaughlinE04 (P Fits erased)
noncomputable section

variable {a L : ℕ}

def insertTest (a p : ℕ) : P a →ₗ[ℝ] P (a+1) :=
  (LinearMap.mul ℝ _ (X 0 ^ p)).comp (rename Fin.succ).toLinearMap

theorem insert_apply (p : ℕ) (f : P a) :
    insertTest a p f = X 0 ^ p * rename Fin.succ f := rfl

theorem insert_perm (p : ℕ) (f : P a) (σ : Perm (Fin a)) :
    insertTest a p (rename σ f) =
      rename (Perm.decomposeFin.symm (0,σ)) (insertTest a p f) := by
  rw [insert_apply,insert_apply,map_mul,map_pow,rename_X,
    Perm.decomposeFin_symm_apply_zero,rename_rename,rename_rename]
  have h : Fin.succ ∘ σ = Perm.decomposeFin.symm (0,σ) ∘ Fin.succ := by
    funext i
    simp
  rw [h]

theorem rename_erased {f : P a} (hf : f ∈ erased a L) :
    rename Fin.succ f ∈ erased (a+1) L := by
  rw [as_sum f,map_sum]
  apply Submodule.sum_mem
  intro e he
  rw [rename_monomial]
  intro d hd
  rw [coeff_monomial,if_neg]
  rintro rfl
  apply (mem_support_iff.mp he)
  apply hf
  intro i
  have h := hd i.succ
  rw [Finsupp.mapDomain_apply (Fin.succ_injective a)] at h
  exact h

theorem high_erased (a : ℕ) {p : ℕ} (hp : L < p) :
    X (0 : Fin (a+1)) ^ p ∈ erased (a+1) L := by
  intro e he
  rw [coeff_X_pow,if_neg]
  rintro rfl
  have := he 0
  simp at this
  omega

/-- Contraction by orbital L-p, in polynomial units. -/
def contract (a L p : ℕ) : State (a+1) L →ₗ[ℝ] State a L where
  toFun x := ⟨x.val.comp (insertTest a p), by
    constructor
    · intro σ f
      rw [LinearMap.comp_apply,LinearMap.comp_apply,insert_perm,x.property.1]
      simp [sgn,Perm.decomposeFin.symm_sign]
    · intro f hf
      exact x.property.2 _ (Ideal.mul_mem_left _ _ (rename_erased hf))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem contract_apply (x : State (a+1) L) (p : ℕ) (f : P a) :
    (contract a L p x).val f = x.val (X 0 ^ p * rename Fin.succ f) := rfl

theorem contract_high (x : State (a+1) L) {p : ℕ} (hp : L < p) :
    contract a L p x = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  exact x.property.2 _ (Ideal.mul_mem_right _ _ (high_erased a hp))

end
end FQHEResearch.LaughlinE05
