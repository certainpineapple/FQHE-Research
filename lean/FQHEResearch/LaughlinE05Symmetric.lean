import FQHEResearch.LaughlinE05TopIndependent
import FQHEResearch.LaughlinE04Special

namespace FQHEResearch.LaughlinE05
open PowerSeries
open FQHEResearch.LaughlinE04 (P g g_mem elem_mem elementary elementary_coeff
  space_symm Capped cap_elementary forward_back)
noncomputable section

abbrev Sym (a : ℕ) := MvPolynomial.symmetricSubalgebra (Fin a) ℝ
variable {a r j : ℕ}

def incl (a : ℕ) : Sym a →ₐ[ℝ] P a := (Sym a).val

theorem incl_injective (a : ℕ) : Function.Injective (incl a) := Subtype.val_injective

def signedElem (a j : ℕ) : Sym a :=
  (-1)^j * ⟨FQHEResearch.LaughlinE04.elem a j,space_symm (elem_mem _ _)⟩

def symE (a : ℕ) : PowerSeries (Sym a) := mk (signedElem a)
def symH (a : ℕ) : PowerSeries (Sym a) :=
  mk fun j => ⟨g a 1 j, space_symm (g_mem _ _ _)⟩
def symG (a r j : ℕ) : Sym a := coeff _ j (symH a ^ r)

theorem map_symE (a : ℕ) :
    map (incl a).toRingHom (symE a) = elementary MvPolynomial.X := by
  ext1 j
  rw [coeff_map,symE,coeff_mk,elementary_coeff]
  change incl a (signedElem a j) = _
  rw [signedElem,map_mul,map_pow,map_neg,map_one]
  rfl

theorem map_symH (a : ℕ) :
    map (incl a).toRingHom (symH a) = complete MvPolynomial.X := by
  ext1 j
  rw [coeff_map,symH,coeff_mk]
  change g a 1 j = _
  simp [g,FQHEResearch.LaughlinE04.complete,complete]

theorem incl_symG (a r j : ℕ) : incl a (symG a r j) = g a r j := by
  change (incl a).toRingHom _ = _
  rw [symG,← coeff_map,map_pow,map_symH,g,complete,
    FQHEResearch.LaughlinE04.complete,Finset.prod_pow]

theorem symE_capped (a : ℕ) : Capped (symE a) a := by
  intro j hj
  apply incl_injective
  rw [map_zero]
  change (incl a).toRingHom _ = _
  rw [← coeff_map,map_symE,cap_elementary _ j hj]

theorem sym_inverse (a : ℕ) : symE a * symH a = 1 := by
  apply PowerSeries.map_injective (incl a).toRingHom (incl_injective a)
  rw [map_mul,map_symE,map_symH,map_one,elementary,complete,← Finset.prod_mul_distrib]
  simp [forward_back]

@[simp] theorem symH_zero (a : ℕ) : coeff _ 0 (symH a) = 1 := by
  apply incl_injective
  rw [map_one]
  change (incl a).toRingHom _ = _
  rw [← coeff_map,map_symH]
  simpa only [row,pow_one] using row_zero (MvPolynomial.X : Fin a → P a) 1

@[simp] theorem symG_zero (a r : ℕ) : symG a r 0 = 1 := by
  rw [symG,coeff_zero_eq_constantCoeff_apply,map_pow,← coeff_zero_eq_constantCoeff_apply,
    symH_zero,one_pow]

theorem symG_one (a j : ℕ) : symG a 1 j = coeff _ j (symH a) := by rw [symG,pow_one]

theorem symG_rows (a r : ℕ) :
    (incl a) ∘ (symG a r) = row MvPolynomial.X r := by
  funext j
  rw [Function.comp_apply,incl_symG,g,row,FQHEResearch.LaughlinE04.complete,complete,
    Finset.prod_pow]

end
end FQHEResearch.LaughlinE05
