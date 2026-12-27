import FQHEResearch.ChargedB01TensorIteratedIntegral

namespace FQHEResearch
open scoped BigOperators
open JainSphereProjectionActual JainSphereChart

/-- Exact full iterated sphere inner product of a tensor-product
mode against an arbitrary finite superposition of product modes.
This is the analytic finite tensor expansion, not a postulated
coefficient-level tensor identity. -/
theorem chargedB01TensorIntegral_finite {I : Type*} [Fintype I]
    (n : ℕ) (r s : Fin n→ℕ) (k : Fin n→ℤ)
    (R S : I→Fin n→ℕ) (K : I→Fin n→ℤ) (c : I→ℂ) :
    chargedB01TensorIntegral n
      (fun x φ=>star (∏ j,chartMode (r j) (s j) (k j) (x j) (φ j))*
        (∑ i,c i*(∏ j : Fin n,chartMode (R i j) (S i j) (K i j) (x j) (φ j)))) =
      ∑ i,c i*(∏ j,chartInner (chartMode (r j) (s j) (k j))
        (chartMode (R i j) (S i j) (K i j))) := by
  classical
  induction n generalizing c with
  | zero => simp [chargedB01TensorIntegral]
  | succ n ih =>
    rw [chargedB01TensorIntegral]
    let tail : I→ℂ := fun i=>∏ j : Fin n,
      chartInner (chartMode (r j.succ) (s j.succ) (k j.succ))
        (chartMode (R i j.succ) (S i j.succ) (K i j.succ))
    let a : ℝ→ℝ→ℂ := chartMode (r 0) (s 0) (k 0)
    let b : I→ℝ→ℝ→ℂ := fun i=>chartMode (R i 0) (S i 0) (K i 0)
    have he (x φ : ℝ) :
        chargedB01TensorIntegral n
          (fun (y ψ : Fin n→ℝ)=>star (∏ j : Fin (n+1),chartMode (r j) (s j) (k j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j))*
            (∑ i,c i*(∏ j : Fin (n+1),chartMode (R i j) (S i j) (K i j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j)))) =
        star (a x φ)*(∑ i,(c i*tail i)*b i x φ) := by
      have hw : (fun (y ψ : Fin n→ℝ)=>star (∏ j : Fin (n+1),chartMode (r j) (s j) (k j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j))*
            (∑ i,c i*(∏ j : Fin (n+1),chartMode (R i j) (S i j) (K i j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j)))) =
          fun y ψ=>star (a x φ)*
            (star (∏ j : Fin n,chartMode (r j.succ) (s j.succ) (k j.succ) (y j) (ψ j))*
             (∑ i,(c i*b i x φ)*(∏ j : Fin n,
                chartMode (R i j.succ) (S i j.succ) (K i j.succ) (y j) (ψ j)))) := by
        funext y ψ
        simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,star_mul,a,b]
        have hh :
            (∑ i,c i*(b i x φ*(∏ j : Fin n,
              chartMode (R i j.succ) (S i j.succ) (K i j.succ) (y j) (ψ j)))) =
            ∑ i,(c i*b i x φ)*(∏ j : Fin n,
              chartMode (R i j.succ) (S i j.succ) (K i j.succ) (y j) (ψ j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        change (star (∏ j : Fin n,
          chartMode (r j.succ) (s j.succ) (k j.succ) (y j) (ψ j))*star (a x φ)) *
          (∑ i,c i*(b i x φ*(∏ j : Fin n,
              chartMode (R i j.succ) (S i j.succ) (K i j.succ) (y j) (ψ j)))) = _
        rw [hh]
        ring
      rw [hw,chargedB01TensorIntegral_Cmul,ih]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      unfold tail
      ring
    have halt :
        chargedB01ChartIntegral (fun x φ=>chargedB01TensorIntegral n
          (fun (y ψ : Fin n→ℝ)=>star (∏ j : Fin (n+1),chartMode (r j) (s j) (k j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j))*
            (∑ i,c i*(∏ j : Fin (n+1),chartMode (R i j) (S i j) (K i j)
              ((show Fin (n+1)→ℝ from Fin.cons x y) j) ((show Fin (n+1)→ℝ from Fin.cons φ ψ) j))))) =
        chargedB01ChartIntegral (fun x φ=>star (a x φ)*(∑ i,(c i*tail i)*b i x φ)) := by
      apply congrArg chargedB01ChartIntegral
      funext x φ
      exact he x φ
    rw [halt]
    have hinner :
        chargedB01ChartIntegral (fun x φ=>star (a x φ)*(∑ i,(c i*tail i)*b i x φ)) =
        chartInner a (fun x φ=>∑ i,(c i*tail i)*b i x φ) := by
      unfold chargedB01ChartIntegral chartInner
      simp
    rw [hinner]
    unfold a b
    rw [chargedB01ChartInner_finite]
    apply Finset.sum_congr rfl
    intro i hi
    unfold tail
    rw [Fin.prod_univ_succ]
    ring

end FQHEResearch
