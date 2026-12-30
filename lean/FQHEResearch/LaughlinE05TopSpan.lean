import FQHEResearch.LaughlinE05Specialize

namespace FQHEResearch.LaughlinE05
open PowerSeries
noncomputable section

variable {r L : ℕ}

def symmetricEquiv (a : ℕ) : FQHEResearch.LaughlinE04.P a ≃ₐ[ℝ] Sym a :=
  MvPolynomial.esymmAlgEquiv ℝ (Fintype.card_fin a)

theorem symmetricEquiv_X (i : Fin r) :
    signedElem r (i.val+1) = (-1)^(i.val+1) * symmetricEquiv r (MvPolynomial.X i) := by
  have he : (symmetricEquiv r (MvPolynomial.X i)).val =
      FQHEResearch.LaughlinE04.elem r (i.val+1) := by
    change (MvPolynomial.esymmAlgHom (Fin r) ℝ r (MvPolynomial.X i)).val = _
    rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.aeval_X]
    rfl
  rw [signedElem]
  exact congrArg (fun z : Sym r => (-1)^(i.val+1) * z) (Subtype.ext he.symm)

def classAt (r L i : ℕ) : TopRing r L := topMap r L (symG r r (L+i))

theorem classAt_eq (r L i : ℕ) :
    classAt r L i = classes (map (topMap r L).toRingHom (symH r)) r L i := by
  rw [← map_classes]
  rfl

theorem classAt_zero (hr : 2 ≤ r) {i : ℕ} (hi : L < i) : classAt r L i = 0 := by
  rw [classAt_eq]
  letI : Algebra ℚ (TopRing r L) := Algebra.compHom _ (algebraMap ℚ ℝ)
  exact classes_zero hr (quotient_acts (le_refl (topExterior (symH r) r L))
    (sym_inverse r) (symH_zero r)) _ hi

theorem element_action (i : Fin r) (j : ℕ) :
    topMap r L (symmetricEquiv r (MvPolynomial.X i)) * classAt r L j =
      (r.choose (i.val+1) : ℝ) • classAt r L (j+(i.val+1)) := by
  let q := (topMap r L).toRingHom
  have h : Acts (map q (symH r)) ((mk 1)^r) (classes (map q (symH r)) r L) :=
    quotient_acts (le_refl (topExterior (symH r) r L)) (sym_inverse r) (symH_zero r)
  have he : Acts (map q (symE r)) ((1-X)^r) (classes (map q (symH r)) r L) :=
    h.inv (by rw [← map_mul,sym_inverse,map_one])
      (by rw [← mul_pow,mk_one_mul_one_sub_eq_one,one_pow])
  have hc := he.coeff_eq j (i.val+1)
  rw [coeff_one_sub_pow,coeff_map,symE,coeff_mk,symmetricEquiv_X,map_mul,
    map_pow,map_neg,map_one,mul_assoc,mul_assoc] at hc
  rw [classAt_eq,classAt_eq,Algebra.smul_def,map_natCast]
  exact (isUnit_one.neg.pow _).mul_right_inj.mp hc

theorem multiplier_span (hr : 2 ≤ r) (p : Sym r) (i : ℕ) :
    topMap r L p * classAt r L i ∈ Submodule.span ℝ (Set.range (newCondition r L)) := by
  let S := Submodule.span ℝ (Set.range (newCondition r L))
  have hmem (j : ℕ) : classAt r L j ∈ S := by
    by_cases hj : j ≤ L
    · exact Submodule.subset_span ⟨⟨j,by omega⟩,rfl⟩
    · rw [classAt_zero hr (by omega : L < j)]
      exact S.zero_mem
  obtain ⟨f,rfl⟩ := (symmetricEquiv r).surjective p
  induction f using MvPolynomial.induction_on generalizing i with
  | C c =>
    change topMap r L (symmetricEquiv r (algebraMap ℝ _ c)) * _ ∈ _
    rw [AlgEquiv.commutes,AlgHom.commutes,← Algebra.smul_def]
    exact S.smul_mem _ (hmem i)
  | add x y hx hy =>
    rw [map_add,map_add,add_mul]
    exact S.add_mem (hx _) (hy _)
  | mul_X x j hx =>
    rw [map_mul,map_mul,mul_assoc,element_action,mul_smul_comm]
    exact S.smul_mem _ (hx _)

end
end FQHEResearch.LaughlinE05
