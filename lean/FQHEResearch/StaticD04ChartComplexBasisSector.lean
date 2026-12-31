import FQHEResearch.StaticD04ChartExactComplexEnergy

/-! The complex signed guiding coordinates actually land in the
prescribed statistics and angular degree sector. Together with the
explicit span theorem this gives exact full physical lift coverage. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

theorem guiding_word_rename (i j : Fin (n+1)) (u : Word (n+1))
    (b : Pattern (n+1)) :
    rename (Equiv.swap i j) (guidingWord u b)=
      guidingWord (u ∘ Equiv.swap i j) (b ∘ Equiv.swap i j) := by
  unfold guidingWord mixedWord
  rw [map_prod]
  refine Fintype.prod_equiv (Equiv.swap i j) _ _ fun k=>?_
  simp [mixedAtom,guidingAtom]
  split_ifs <;> simp

theorem complex_signed_statistics (u : ι → Word (n+1)) (x : ι → ℂ) :
    Statistics l (complexSignedGuiding (l+1) u x) := by
  intro i j hne b
  unfold complexSignedGuiding
  simp only [map_sum,Finset.mul_sum,← C_mul',map_mul,rename_C,guiding_word_rename]
  refine Finset.sum_congr rfl fun a _=>?_
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j : Equiv.Perm (Fin (n+1))))
    _ _ fun σ=>?_
  change _ = (-1:P (n+1))^l *
    (C (x a) * C (exchange (l+1) (σ*Equiv.swap i j):ℂ) *
      guidingWord ((u a ∘ σ) ∘ Equiv.swap i j) (b ∘ Equiv.swap i j))
  rw [exchange_swap hne]
  push_cast
  simp only [map_mul,map_pow,map_neg,map_one]
  have hsign : (-1:P (n+1))^l*(-1)^l=1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  symm
  calc
    _ = ((-1:P (n+1))^l*(-1)^l) * (C (x a) * C (exchange (l+1) σ:ℂ) *
      guidingWord ((u a ∘ σ) ∘ Equiv.swap i j) (b ∘ Equiv.swap i j)) := by ring
    _ = _ := by rw [hsign,one_mul]

theorem guiding_word_degree {w : Word (n+1)} (hw : Weight d w) :
    Degree d (guidingWord w) := by
  intro b
  rw [guiding_word_monomial]
  split_ifs with h
  · subst b
    apply isHomogeneous_monomial
    rw [Finsupp.degree,Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>
      Finsupp.not_mem_support_iff.mp hi)]
    simpa [powersOf_apply] using hw
  · exact isHomogeneous_zero _ _ _

theorem complex_signed_degree (u : ι → Word (n+1))
    (hu : ∀ i,Weight d (u i)) (x : ι → ℂ) :
    Degree d (complexSignedGuiding (l+1) u x) := by
  intro b
  unfold complexSignedGuiding
  refine IsHomogeneous.sum _ _ _ fun a _=>IsHomogeneous.sum _ _ _ fun σ _=>?_
  rw [← C_mul']
  simpa only [zero_add] using (isHomogeneous_C (Fin (n+1)) (x a*(exchange (l+1) σ:ℂ))).mul
    (guiding_word_degree (weight_perm (hu a) σ) b)

end
end FQHEResearch.StaticD05.ChartBinding
