import FQHEResearch.JainK01Grade
import FQHEResearch.JainK01Shell

/-! Paper II, Appendix A1. Total degree of the complete shell
and the diagonal angular momentum generator. -/

open MvPolynomial
namespace FQHEResearch.JainK01Height
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Grade JainK01Shell JainK01Projection
open JainK01Sphere JainA02PhysicalDelta JainA02FluxBasis JainA02FluxOperators

variable {N n M p : ℕ}

theorem twice_pairs (n : ℕ) : 2*n.choose 2 + n = n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

def labels (s : Shell N n) : Index N → Label := fun i => ((s i).1.val,(s i).2)

theorem shift_sum (s : Shell N n) (t : ℕ) (h : grade p t (labels s)) :
    t + 3*n = p*(N+1).choose 2 + 3*n.choose 2 := by
  have he : ∑ i : Fin n, i.val = n.choose 2 := by
    simpa only [Finset.sum_range_id,Nat.choose_two_right,id] using
      Fin.sum_univ_eq_sum_range (fun j => j) n
  have ha : ∑ i, (labels s i).1 = 3*n.choose 2 := by
    change ∑ i, (s i).1.val = _
    rw [Equiv.sum_comp s (fun z => z.1.val),Fintype.sum_prod_type]
    simp [← Finset.mul_sum,he]
  have hr : ∑ i, (labels s i).2.val = 3*n := by
    change ∑ i, (s i).2.val = _
    rw [Equiv.sum_comp s (fun z => z.2.val),Fintype.sum_prod_type]
    simp [show ∑ i : Fin 3, i.val = 3 by decide,mul_comm]
  unfold grade at h
  rwa [ha,hr] at h

theorem wave_degree (s : Shell N n) (hn : 3 ≤ n) (p : ℕ) (x : Exp N)
    (hx : coordinates N (wave s p).val x ≠ 0) : 2*(∑ i, x i) = (N+1)*flux n p := by
  have hs := congrFun (physical_projected s hn p) x
  have h := slater_grade p (labels s) (shellRow (flux n p) ∘ s)
    (by intro i b y hy; exact of_not_not fun h' => hy (if_neg h')) x
    (by rw [← hs,Pi.smul_apply]; exact smul_ne_zero (pow_ne_zero _ (scale_ne _)) hx)
  have ht := shift_sum s _ h
  have hN := shell_count s
  have hf : flux n p + 3 = p*N+n := by
    unfold flux
    rw [show 3*n-1=N by omega]
    omega
  have hq := twice_pairs (N+1)
  have hr := twice_pairs n
  nlinarith [congrArg (fun a => (N+1)*a) hf,congrArg (fun a => p*a) hq,
    congrArg (fun a => a*n) hN]

theorem zero_weight (f : FluxSpace N M)
    (h : ∀ x, coordinates N f.val x ≠ 0 → 2*(∑ i, x i) = (N+1)*M) :
    zFlux Finset.univ f = 0 := by
  apply coeffVector_injective
  funext a
  rw [zFlux_coeff,map_zero,Pi.zero_apply]
  by_cases hz : coeffVector f a = 0
  · rw [hz,mul_zero]
  have he : 2*configDeficit Finset.univ a = (N+1)*M :=
    h (fun i => (a i).val) hz
  rw [configTwiceZ,Finset.card_univ,Fintype.card_fin,← he,Nat.cast_mul,Nat.cast_ofNat,
    sub_self,zero_mul]

theorem wave_z (s : Shell N n) (hn : 3 ≤ n) (p : ℕ) :
    zFlux Finset.univ (wave s p) = 0 := zero_weight _ (wave_degree s hn p)

end FQHEResearch.JainK01Height
