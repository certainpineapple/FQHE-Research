import FQHEResearch.ChargedC02Functional
import FQHEResearch.ChargedC01Root
import FQHEResearch.ChargedC01Jet
import FQHEResearch.ChargedC01Families

/-! Two columns with a common first-order zero are invisible
to square-free coefficient extraction. -/

namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows

variable {n r : ℕ}

theorem split_arg (i : Fin r) {f : Scalar r} (h : Regular f)
    (hz : ∀ u, u i = 0 → f u = 0) :
    ∃ g : Scalar r, Regular g ∧ ∀ u, f u = u i * g u := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := remainder_at i 0 a
    refine ⟨fun u => MvPolynomial.eval u b, ⟨b,fun u => rfl⟩,fun u => ?_⟩
    rw [← ha,hb,ha,hz _ (Function.update_self ..),add_zero,sub_zero]

theorem sample_reg (Y : Args r → Fin n → Row) (h : ∀ i, Family (fun u => Y u i))
    (Z : Fin n → Probe) : Regular (fun u => sample (Y u) Z) := by
  simp only [sample,Matrix.det_apply',Matrix.of_apply]
  let M := fun (σ : Equiv.Perm (Fin n)) (u : Args r) =>
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, Z j (Y u (σ j))
  have hM (σ) : Regular (M σ) :=
    (reg_const _).mul (reg_prod _ (fun j u => Z j (Y u (σ j)))
      (fun j _ => (h (σ j)).regular _))
  choose a ha using show ∀ σ, ∃ a, ∀ u, MvPolynomial.eval u a = M σ u from hM
  exact ⟨∑ σ, a σ,fun u => by rw [map_sum]; exact Finset.sum_congr rfl fun σ _ => ha σ u⟩

theorem square_columns (Y : Args r → Fin (n+2) → Row) (h : ∀ a, Family (fun u => Y u a))
    (Z : Fin (n+2) → Probe) {g : Scalar r} (hg : Regular g)
    (hz : ∀ a b, a ≠ b → (∀ u, Z 0 (Y u a) = 0) ∨
      ∃ i, (∀ u, u i = 0 → Z 0 (Y u a) = 0) ∧
        (∀ u, u i = 0 → Z (Fin.succ 0) (Y u b) = 0)) :
    jet r (fun u => g u * sample (Y u) Z) = 0 := by
  let M (σ : Equiv.Perm (Fin (n+2))) (u : Args r) :=
    g u * (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, Z j (Y u (σ j)))
  have he : (fun u => g u * sample (Y u) Z) = ∑ σ, M σ := by
    ext u
    simp only [M,sample,Matrix.det_apply',Matrix.of_apply,Finset.sum_apply,Finset.mul_sum]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  rcases hz (σ 0) (σ (Fin.succ 0)) (σ.injective.ne (Fin.succ_ne_zero _).symm) with h0 | ⟨i,h1,h2⟩
  · have hM : M σ = 0 := by
      ext u
      simp [M,Fin.prod_univ_succ,h0]
    rw [hM,map_zero]
  obtain ⟨a,ha,ea⟩ := split_arg i ((h _).regular _) h1
  obtain ⟨b,hb,eb⟩ := split_arg i ((h _).regular _) h2
  let R (j : Fin n) (u : Args r) := Z j.succ.succ (Y u (σ j.succ.succ))
  have hR := reg_prod Finset.univ R fun j _ => (h _).regular _
  have hq := jet_square i (hg.mul ((reg_const ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul
    (ha.mul (hb.mul hR))))
  refine Eq.trans (congrArg (jet r) ?_) hq
  ext u
  simp only [M,Fin.prod_univ_succ,ea,eb,R]
  ring

end FQHEResearch.ChargedC02
