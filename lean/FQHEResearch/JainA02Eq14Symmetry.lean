import FQHEResearch.JainA02CompactEq14

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02Eq14Symmetry
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors

/-- Unordered pair represented in increasing order, preserving
actual orientation up to an irrelevant even power. -/
def sortedEdge {k : ℕ} (a b : Fin k) (hne : a≠b) : CenterEdge k :=
  if h : a.val<b.val then ⟨(a,b),h⟩
  else ⟨(b,a),by
    have hn : a.val≠b.val:=fun h=>hne (Fin.ext h)
    change (b.val < a.val)
    omega⟩

theorem sortedEdge_swap {k : ℕ} (a b : Fin k) (hne : a≠b) :
    sortedEdge a b hne=sortedEdge b a hne.symm := by
  unfold sortedEdge
  split_ifs <;> simp_all <;> omega

theorem sortedEdge_true {k : ℕ} (e : CenterEdge k) :
    sortedEdge e.val.1 e.val.2 (fun h=>by have hh:=e.prop; rw [h] at hh; omega)=e := by
  unfold sortedEdge
  rw [dif_pos e.prop]

def permEdge {k : ℕ} (σ : Equiv.Perm (Fin k)) : CenterEdge k→CenterEdge k :=
  fun e=>sortedEdge (σ e.val.1) (σ e.val.2)
    (σ.injective.ne (fun h=>by have he:=e.prop; rw [h] at he; omega))

theorem permEdge_inverse {k : ℕ} (σ : Equiv.Perm (Fin k)) (e : CenterEdge k) :
    permEdge σ.symm (permEdge σ e)=e := by
  unfold permEdge
  have hp : e.val.1 < e.val.2 := e.prop
  have hn : ¬e.val.2 < e.val.1 := not_lt_of_ge hp.le
  by_cases h : σ e.val.1 < σ e.val.2 <;> simp [sortedEdge,h,hp,hn,Equiv.symm_apply_apply]

noncomputable def edgePermEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (CenterEdge k) where
  toFun := permEdge σ
  invFun := permEdge σ.symm
  left_inv := permEdge_inverse σ
  right_inv e:=by simpa using permEdge_inverse σ.symm e

/-- Actual even Vandermonde pair product is invariant under
permuting its variable labels. One orientation reversal gives
the same power 2j. -/
theorem even_pair_product_permute {k : ℕ} {I : Type*} [DecidableEq I]
    (f : Fin k→I) (σ : Equiv.Perm (Fin k)) (j : ℕ) :
    (∏ e : CenterEdge k,(MvPolynomial.X (f (σ e.val.2))-MvPolynomial.X (f (σ e.val.1)) : MvPolynomial I ℂ)^(2*j))=
      ∏ e : CenterEdge k,(MvPolynomial.X (f e.val.2)-MvPolynomial.X (f e.val.1))^(2*j) := by
  conv_rhs => rw [← Equiv.prod_comp (edgePermEquiv σ)]
  apply Finset.prod_congr rfl
  intro e _
  change _=(MvPolynomial.X (f (permEdge σ e).val.2)-MvPolynomial.X (f (permEdge σ e).val.1) : MvPolynomial I ℂ)^(2*j)
  unfold permEdge sortedEdge
  split_ifs
  · rfl
  · rw [pow_mul,pow_mul]
    congr 1
    ring

/-- Actual complete Eq14 factor is separately symmetric under
center and singleton permutations. No normalization factor
or sign survives because the pair powers are even. -/
theorem Eq14_center_sym {k s : ℕ} (σ : Equiv.Perm (Fin k)) :
    MvPolynomial.rename (Sum.map σ (id : Fin s→Fin s)) (Eq14GroupedFactor k s)=Eq14GroupedFactor k s := by
  unfold Eq14GroupedFactor
  simp only [map_mul,map_prod,map_pow,map_sub,MvPolynomial.rename_X,Sum.map_inl,Sum.map_inr,id_eq]
  have h₁ := even_pair_product_permute (I:=Fin k⊕Fin s) (Sum.inl) σ 3
  norm_num at h₁
  rw [h₁]
  have h₂ :
      (∏ e : Fin k×Fin s,(MvPolynomial.X (Sum.inl (σ e.1))-MvPolynomial.X (Sum.inr e.2) : RPoly k s)^2)=
      ∏ e : Fin k×Fin s,(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2) : RPoly k s)^2 := by
    exact (Equiv.prodCongr σ (Equiv.refl (Fin s))).prod_comp
      (fun e : Fin k×Fin s=>(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2) : RPoly k s)^2)
  rw [h₂]

theorem Eq14_singleton_sym {k s : ℕ} (σ : Equiv.Perm (Fin s)) :
    MvPolynomial.rename (Sum.map (id : Fin k→Fin k) σ) (Eq14GroupedFactor k s)=Eq14GroupedFactor k s := by
  unfold Eq14GroupedFactor
  simp only [map_mul,map_prod,map_pow,map_sub,MvPolynomial.rename_X,Sum.map_inl,Sum.map_inr,id_eq]
  have h₃ := even_pair_product_permute (I:=Fin k⊕Fin s) (Sum.inr) σ 1
  norm_num at h₃
  rw [h₃]
  have h₂ :
      (∏ e : Fin k×Fin s,(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr (σ e.2)) : RPoly k s)^2)=
      ∏ e : Fin k×Fin s,(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2) : RPoly k s)^2 := by
    exact (Equiv.prodCongr (Equiv.refl (Fin k)) σ).prod_comp
      (fun e : Fin k×Fin s=>(MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2) : RPoly k s)^2)
  rw [h₂]

/-- Actual Eq14 residual quotient inherits center symmetry
from the physical restricted P, because exact extracted
factor is nonzero and separately symmetric. -/
theorem Eq14_residual_center_sym {k s : ℕ} (P T : RPoly k s) (hP : P≠0)
    (h : P=Eq14GroupedFactor k s*T)
    (hSym : ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) P=P) :
    ∀ σ : Equiv.Perm (Fin k),MvPolynomial.rename (Sum.map σ id) T=T := by
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  have hG : Eq14GroupedFactor k s≠0 := fun hz=>hP (by rw [h,hz,zero_mul])
  intro σ
  have he := hSym σ
  rw [h,map_mul,Eq14_center_sym] at he
  exact mul_left_cancel₀ hG he

end FQHEResearch.JainA02Eq14Symmetry
