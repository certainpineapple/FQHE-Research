import FQHEResearch.ChargedB05Minor
import FQHEResearch.ChargedB05Coherence

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Polynomial

variable {p m q : ℕ}

noncomputable def Atest (j : ℕ) : Row →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ j).comp (LinearMap.fst ℂ _ _)

noncomputable def Btest (j : ℕ) : Row →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ j).comp (LinearMap.snd ℂ _ _)

theorem Atest_apply (j : ℕ) (r : Row) : Atest j r = r.1.coeff j := rfl
theorem Btest_apply (j : ℕ) (r : Row) : Btest j r = r.2.coeff j := rfl

noncomputable def queries (m : ℕ) (l : Fin q → Row →ₗ[ℂ] ℂ) :
    Fin (q+1) → Row →ₗ[ℂ] ℂ := Fin.cons (-Btest (m+3)) l

private theorem low_query (l : Fin q → Row →ₗ[ℂ] ℂ)
    (r : Row) (hr : r ∈ Shell p m q) : queries m l 0 r = 0 := by
  rw [queries,Fin.cons_zero,LinearMap.neg_apply,Btest_apply,hr.2.1 _ le_rfl,neg_zero]

private theorem head_minor (l : Fin q → Row →ₗ[ℂ] ℂ)
    (r : Row) (T : Fin q → Row) (ht : ∀ i,T i ∈ Shell p m q) :
    (Matrix.of fun i j => queries m l j (head r T i)).det =
      queries m l 0 r * (Matrix.of fun i j=>l j (T i)).det := by
  rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  simp only [Matrix.of_apply,head_succ,fun i=>low_query l _ (ht i),mul_zero,zero_mul,
    Finset.sum_const_zero,add_zero,head_zero,Fin.val_zero,pow_zero,one_mul]
  congr 2

/-- C.4 in dual form. The functional vanishes on the *whole* ordinary
image, and extracts any chosen auxiliary exterior minor on theta.
The same test works simultaneously for all lists T of rows in K. -/
theorem read_theta (hp : 1 ≤ p) (hm : m+5 ≤ q+1) (l : Fin q → Row →ₗ[ℂ] ℂ) :
    ∃ L : P q →ₗ[ℂ] ℂ, ordinary p m q ≤ LinearMap.ker L ∧
      ∀ T : Fin q → Row, (∀ i, InK (p*q) m (T i)) →
        L (theta p m T) = (Matrix.of fun i j => l j (T i)).det := by
  obtain ⟨L,hL⟩ := read_minor (p:=p) (m:=m+1) hp (by omega) (queries m l)
  refine ⟨L,ordinary_le hp (by omega) _ ?_,?_⟩
  · intro R hR
    rw [LinearMap.mem_ker,hL _ (fun i=>next_shell (hR i)),Matrix.det_succ_column_zero]
    exact Finset.sum_eq_zero fun i _=>by rw [Matrix.of_apply,low_query l _ (hR i),mul_zero,zero_mul]
  · intro T hT
    have ht (i) : T i ∈ Shell p m q := (hT i).low
    have h (i) : L (localDet p (head (a m) (shift T i))) = 0 := by
      have hz (j) : shift T i j ∈ Shell p m q :=
        update_low i ht (hT i).z_low j
      rw [hL (head (a m) (shift T i)) (head_low (e_low _ le_rfl) (fun j=>next_shell (hz j))),
        head_minor l _ _ hz,queries,Fin.cons_zero,LinearMap.neg_apply,Btest_apply]
      simp [a,e]
    rw [theta,map_add,map_smul,rho,map_sum,
      hL _ (head_low (b_high _ _) (fun i=>next_shell (ht i))),head_minor l _ _ ht]
    simp only [h,Finset.sum_const_zero,smul_zero,add_zero,queries,Fin.cons_zero,
      LinearMap.neg_apply,Btest_apply,b]
    simp

end FQHEResearch.Exciton
