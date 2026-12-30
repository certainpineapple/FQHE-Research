import FQHEResearch.ChargedB03SixLabels

/-! Coefficients of S(0,0,v,v,x,y) are short sums over the two
exponents that merge at v. Keep all six variables labelled. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainSixDirectionPolynomials

abbrev TriExp := Fin 3 →₀ ℕ

noncomputable def idx (v x y : ℕ) : TriExp :=
  Finsupp.equivFunOnFinite.symm ![v,x,y]

noncomputable def row (a b x y : ℕ) : Exp := exp6 ![0,0,a,b,x,y]

noncomputable def fuse : P 5 →ₐ[ℂ] P 2 := aeval ![0,0,X 0,X 0,X 1,X 2]

theorem mono3 (v x y : ℕ) (c : ℂ) :
    monomial (idx v x y) c = C c * (X 0 ^ v * (X 1 ^ x * X 2 ^ y)) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three,mul_assoc (X _ ^ _)]
  rfl

theorem fuse_mono (d : Exp) (c : ℂ) :
    fuse (monomial d c) = if d 0 = 0 ∧ d 1 = 0 then
      monomial (idx (d 2+d 3) (d 4) (d 5)) c else 0 := by
  rw [fuse,aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change C c * ((0:P 2)^d 0 * (0^d 1 * (X 0^d 2 * (X 0^d 3 * (X 1^d 4 * X 2^d 5))))) = _
  by_cases h0 : d 0 = 0
  · by_cases h1 : d 1 = 0
    · rw [if_pos ⟨h0,h1⟩,mono3,pow_add,h0,h1,pow_zero,one_mul,one_mul,mul_assoc (X 0 ^ _)]
    simp [h1,zero_pow h1]
  simp [h0,zero_pow h0]

theorem fuse_coeff (F : P 5) (v x y : ℕ) :
    coeff (idx v x y) (fuse F) =
      ∑ a ∈ Finset.range (v+1), coeff (row a (v-a) x y) F := by
  let g (a) := row a (v-a) x y
  let B := (Finset.range (v+1)).image g
  let S := F.support ∪ B
  have hF : F = ∑ d ∈ S, monomial d (coeff d F) := by
    refine (as_sum F).trans (Finset.sum_subset Finset.subset_union_left ?_)
    intro d _ hn
    rw [show coeff d F = 0 from not_ne_iff.mp (mt mem_support_iff.mpr hn),map_zero]
  have hs : ∑ d ∈ S, coeff (idx v x y) (fuse (monomial d (coeff d F))) =
      ∑ d ∈ B, coeff d F := by
    rw [← Finset.sum_subset (show B ⊆ S from Finset.subset_union_right)
      (f:=fun d => coeff (idx v x y) (fuse (monomial d (coeff d F))))]
    · apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hd
      have he : a+(v-a) = v := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
      rw [fuse_mono,if_pos ⟨rfl,rfl⟩]
      change coeff (idx v x y) (monomial (idx (a+(v-a)) x y) _) = _
      rw [he,coeff_monomial,if_pos rfl]
    · intro d _ hn
      rw [fuse_mono]
      split
      · rename_i h
        rw [coeff_monomial,if_neg]
        intro he
        have ht : d 2+d 3 = v := DFunLike.congr_fun he 0
        have hu : d 4 = x := DFunLike.congr_fun he 1
        have hw : d 5 = y := DFunLike.congr_fun he 2
        apply hn
        refine Finset.mem_image.mpr ⟨d 2,Finset.mem_range.mpr (by omega),?_⟩
        ext i
        fin_cases i <;> simp [g,row,exp6_apply,h.1,h.2,hu,hw] <;> omega
      exact coeff_zero _
  conv_lhs => rw [hF,map_sum,coeff_sum,hs]
  exact Finset.sum_image (show Set.InjOn g _ from fun a _ b _ he => DFunLike.congr_fun he 2)

end FQHEResearch.SingleHole.Six
