import FQHEResearch.ChargedF05Degrees
import FQHEResearch.JainA05RankStabilityClosure

/-! V.1 and U.13 without a size hypothesis. Sorting injective ordinary
row indices gives the filled weights 0, 1, 1, 2, 2, ... as a lower bound. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA05LocalRows JainA05RankStability.Exterior JainA02RelativeIdeal

variable {q p : ℕ}

private def label (b : Bool × ℕ) := if b.1 then 2*b.2 else 2*b.2+1

private theorem label_injective : Function.Injective label := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  cases a <;> cases b <;> simp [label] at h ⊢ <;> omega

private theorem filled_sum (m : ℕ) :
    ∑ i ∈ Finset.range m, (i+1)/2 = m^2/4 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,show (m+1)^2 = m^2+2*m+1 by ring]
    have := square_mod_four m
    by_cases h : m%2 = 0 <;> omega

private theorem mono_bound {f : Fin (q+1) → ℕ} (h : StrictMono f)
    (i : Fin (q+1)) : i.val ≤ f i := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have ht := h (Fin.castSucc_lt_succ j)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ht)

theorem weight_min {b : Fin (q+1) → Bool × ℕ} (hb : Function.Injective b) :
    (q+1)^2/4 ≤ ∑ i, ordinaryWeight (b i) := by
  let σ := Tuple.sort (label ∘ b)
  have h := (Tuple.monotone_sort (label ∘ b)).strictMono_of_injective
    ((label_injective.comp hb).comp σ.injective)
  rw [← filled_sum,← Fin.sum_univ_eq_sum_range (fun j => (j+1)/2),
      ← Equiv.sum_comp σ (fun i => ordinaryWeight (b i))]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : i.val ≤ label (b (σ i)) := mono_bound h i
  unfold label at he
  unfold ordinaryWeight
  split_ifs at he ⊢ <;> omega

theorem disk_minimum (hp : 1 ≤ p) {f : P q} (hf : f ∈ U q p)
    (d : Exp q) (hd : coeff d f ≠ 0) : base p (q+1) ≤ d.degree := by
  by_contra h
  let V := LinearMap.ker (MvPolynomial.lcoeff ℂ d)
  have hle : U q p ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r,rfl⟩
    apply localDet_ordinary_span hp
    intro b
    change coeff d (localDet p (ordinary ∘ b)) = 0
    by_contra hb
    have hn : localDet p (ordinary ∘ b) ≠ 0 := by intro he; simp [he] at hb
    have hm := weight_min (localDet_labels_injective p ordinary b hn)
    have hg := localDet_coeff_grade p _ (ordinaryWeight ∘ b) (fun i => ordinary_grade (b i)) d hb
    simp only [Function.comp_apply,← degree_eq_sum] at hg
    unfold base at h
    omega
  exact hd (hle hf)

end FQHEResearch.OrbitalWindow
