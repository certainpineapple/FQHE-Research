import FQHEResearch.ChargedF05Minimum
import FQHEResearch.JainA05DetectorSplit
import FQHEResearch.JainA05LocalOrdersSplit

/-! U.13 implies that a nonzero coefficient cannot occupy an entire
sufficiently long interval of orbitals. No upper flux bound is needed. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05LocalRows JainA05RankStability.Exterior JainA02RelativeIdeal
open JainA05Detector JainA05LocalOrders

variable {p n : ℕ} {f : P n} {d : Exp n}

theorem subset_bound (hp : 1 ≤ p) (hf : f ∈ U n p) (hd : coeff d f ≠ 0)
    (s : Finset (Fin (n+1))) (M : ℕ) (hs : ∀ i ∈ s, d i ≤ M) :
    base p s.card ≤ s.card * M := by
  by_cases h : s = Finset.univ
  · subst s
    rw [Finset.card_univ,Fintype.card_fin]
    refine (disk_minimum hp hf d hd).trans ?_
    rw [degree_eq_sum]
    simpa using Finset.sum_le_sum (s:=Finset.univ) (f:=fun i => d i)
      (g:=fun _ => M) hs
  have hlt : s.card < n+1 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
  by_cases h0 : s.card = 0
  · simp [h0,base]
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨q,e,hi,_⟩ := exists_split s hr hlt
  rw [coeff_separate e] at hd
  rw [hr]
  refine (disk_minimum hp (coefficient_U e _ hp hf) _ hd).trans ?_
  rw [degree_eq_sum]
  have hle (i : Fin (r+1)) (_ : i ∈ Finset.univ) :
      restrictExp (inIdx e) d i ≤ M := hs _ (hi i)
  simpa using Finset.sum_le_sum hle

private theorem crowded (hp : 2 ≤ p) {m A L : ℕ} (hL : L = 8*(A+2)) (hm : L ≤ m) :
    m * (A+L) < base p m := by
  have h₁ := base_add (p:=p) (m:=m) (by omega) (by omega)
  have h₂ := Nat.mul_le_mul_right (m.choose 2) hp
  have h₃ := choose_two m
  have h₄ := square_mod_four m
  have h₅ : m%2 ≤ 1 := by omega
  have h₆ := Nat.mul_le_mul_left m hm
  nlinarith

theorem missing_shift (hp : 2 ≤ p) (hf : f ∈ U n p) (hd : coeff d f ≠ 0)
    (B i : ℕ) : ∃ S, B < S ∧ S ≤ B + 8*(B+1+i+2) ∧ ∀ j, d j ≠ S+i := by
  let A := B+1+i
  let L := 8*(A+2)
  let s := Finset.univ.filter fun j => d j ≤ A+L
  have h := subset_bound (by omega) hf hd s (A+L) (fun _ hj => (Finset.mem_filter.mp hj).2)
  by_contra! hbad
  have hsub : Finset.range L ⊆ s.image (fun j => d j - A) := by
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨j,hj⟩ := hbad (B+1+k) (by omega) (by unfold L A at hk; omega)
    refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩ <;>
      unfold A <;> omega
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at hcard
  exact not_le_of_gt (crowded hp rfl hcard) h

end FQHEResearch.OrbitalWindow
