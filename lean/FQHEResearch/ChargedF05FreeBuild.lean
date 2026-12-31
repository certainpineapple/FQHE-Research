import FQHEResearch.ChargedF05Built
import FQHEResearch.ChargedF05OrbitBuild

/-! W.I for a zero next table. Orbit sums span the symmetric
polynomials in the remaining free variables. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {k n j p : ℕ}

def average (F : V n) : V n := ∑ σ : Perm (Fin n), rename σ F

theorem avg_sym (F : V n) : Sym (average F) := by
  intro σ
  simp only [average,map_sum,rename_rename]
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => rename τ F)

theorem avg_monomial (d : Fin n →₀ ℕ) (a : ℂ) :
    average (monomial d a) = C a * orbit d := by
  rw [average,monomial_eq,Finsupp.prod_fintype _ _ (by simp),orbit,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.inv (Perm (Fin n))) _ _ ?_
  intro σ
  simp only [map_mul,map_prod,map_pow,rename_C,rename_X]
  congr 1
  exact Fintype.prod_equiv σ _ _ (fun i => by simp)

theorem free_avg (hp : 2 ≤ p) (F : V n) :
    Free p (fun _ : Chart k j => average F) := by
  rw [F.as_sum]
  simp only [Free,average,map_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Built.sum _ _ ?_
  intro d _
  have h := Built.scale (F.coeff d) (orbit_build (k:=k) (j:=j) hp (n:=n) d)
  have e := avg_monomial d (F.coeff d)
  unfold average at e
  simp only [← Finset.mul_sum,e,mul_left_comm _ (C (F.coeff d))]
  exact h

theorem free_fixed (hp : 2 ≤ p) (F : V n) (h : Sym F) :
    Free p (fun _ : Chart k j => F) := by
  have hc : (Fintype.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he : average F = (Fintype.card (Perm (Fin n)) : ℂ) • F := by
    unfold Sym at h
    simp only [average,h,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  simpa only [he,inv_smul_smul₀ hc] using
    (free_avg (k:=k) (j:=j) hp F).scale (Fintype.card (Perm (Fin n)) : ℂ)⁻¹

theorem free_coeff (hp : 2 ≤ p) {a : Chart k j → ℂ} (ha : a ∈ coeffs k j)
    (F : V n) (h : Sym F) :
    Free p (fun q => a q • F) := by
  obtain ⟨R,rfl⟩ := ha
  change Free p (fun q => scalar k j R q • F)
  induction R using MvPolynomial.induction_on generalizing F with
  | C b =>
    have he (q : Chart k j) : scalar k j (C b) q = b := by simp [scalar]
    simp only [he]
    exact (free_fixed hp F h).scale b
  | add R S hr hs =>
    simp only [map_add,Pi.add_apply,add_smul]
    exact (hr F h).add (hs F h)
  | mul_X R i hr =>
    have g := Built.times (hr F h) (X i)
    simp only [map_mul,Pi.mul_apply,smul_eq_C_mul] at *
    cases i with
    | inl i =>
      simp only [scalar,realize,aeval_X,Sum.elim_inl,Free] at *
      convert g using 1
      ext q : 1
      ring
    | inr a =>
      have hs : Sym (F * powers n a) := by
        intro σ
        rw [map_mul,h σ,powers,map_sum]
        simp only [map_pow,rename_X]
        rw [Equiv.sum_comp σ (fun i => (X i : V n)^a)]
      have H := g.sub (hr _ hs)
      simp only [scalar,realize,aeval_X,Sum.elim_inr,Free] at *
      convert H using 1
      ext q : 1
      ring

end FQHEResearch.OrbitalWindow.Mark
