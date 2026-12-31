import FQHEResearch.ChargedF06Measure
import FQHEResearch.JainA05ProbeSpan
import FQHEResearch.ChargedF04Support

/-! Paper IV, F06. At exterior size n, the degree budget D and the
cross shift ps can be tested separately. No restriction to a relative
angular momentum channel is made on the positive terms. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA05RankStability.Exterior JainA02RelativeIdeal
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA05CoefficientDegree
open JainA05ProbeSpan ParticleSupport JainA05LocalRows

variable {n c k q r D p t J : ℕ}

private theorem wrong_size (p D : ℕ) (hq : q+1+(r+1) = 2*n)
    (ht : t+(r+1)-p*(r+1).choose 2 < n) (T : Finset (Fin (2*(n+c))))
    (hT : T.card ≠ q+1) :
    orderedTensor p D (internal n r p t) T = 0 := by
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun u _ => ?_
  suffices fullTerm p u (internal n r p t) T = 0 by rw [this,smul_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : word (laurentDown n c p) u T (b.map (embed n c)) = 0
  · rw [h,zero_smul]
  have hw := word_card _ _ h
  rw [Finset.card_map] at hw
  have hb : bᶜ.card ≠ r+1 := by
    have hc := b.card_add_card_compl
    rw [Fintype.card_fin] at hc
    omega
  rw [← projectIn_word ht]
  simp only [projectIn,wedgeDet,dif_neg hb,map_zero,smul_zero]

theorem uncapped_tensor_span (c : ℕ) (hp : 1 ≤ p) (hD : D = t+(r+1)-p*(r+1).choose 2)
    (hd : D < n) (hq : q+1+(r+1) = 2*n) :
    Ugrade r p t ≤ Submodule.span ℂ
      (Set.range (fun T : Wedge (n+c) (q+1) => orderedTensor p D (internal n r p t) T.val)) := by
  have ht : t+(r+1)-p*(r+1).choose 2 < n := by omega
  have hg (a) (ha : internal n r p t a ≠ 0) : weight rowWeight a ≤ D := by
    have h := internal_grade p t a ha
    omega
  rw [← internal_span hp t ht]
  refine le_trans (ordered_span_le (c:=c) p hd _ hg) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T,rfl⟩
  by_cases hc : T.card = q+1
  · exact Submodule.subset_span ⟨⟨T,hc⟩,rfl⟩
  · rw [wrong_size p D hq ht T hc]
    exact Submodule.zero_mem _

theorem short_span (hp : 1 ≤ p) (hD : D = t+(r+1)-p*(r+1).choose 2)
    (hd : D < n) (hn : (p+1)*(r+1)+J+2 ≤ n) (hq : q+1+(r+1) = 2*n) :
    Ugrade r p t ≤ Submodule.span ℂ
      (Set.range (orderedMeasure n (p*(r+1)+J) q r p t D J)) := by
  rw [Nat.add_mul, Nat.one_mul] at hn
  rw [orderedMeasure,external_span J (by omega) hp (by omega)]
  exact uncapped_tensor_span _ hp hD hd hq

theorem clear_le (e : Split (N k) q r) (t L p : ℕ) :
    Submodule.span ℂ (Set.range (slice t (clear L (separate e (physicalNative k p))))) ≤
      support e (Submodule.span ℂ {physicalNative k p}) := by
  rw [clear_span]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,rfl⟩
  change homogeneousComponent t (coefficient e d (physicalNative k p)) ∈ _
  rw [homogeneousComponent_of_mem (coefficient_homogeneous e d (native_grade k p))]
  split
  · exact slice_mem e (Submodule.subset_span (Set.mem_singleton _)) d
  · exact Submodule.zero_mem _

theorem short_measured (e : Split (N k) q r) (hp : 1 ≤ p) (t D L : ℕ)
    (hD : D = t+(r+1)-p*(r+1).choose 2) (hL : L = D+1)
    (hj : 0 < J) (hjl : J ≤ L) (hlc : L ≤ p*(r+1)+J) (hd : D < k+3) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ a, slice t (clear L (separate e (physicalNative k p)))
      (constantExp q (L-J)+a) =
      b • orderedMeasure (k+3) (p*(r+1)+J) q r p t D J a := by
  obtain ⟨b,hb,he⟩ := physicalNative_expanded e hp t
    (show L = t+(r+1)-p*(r+1).choose 2+1 by omega)
  refine ⟨b,hb,fun a => (he (constantExp q (L-J)+a)).trans ?_⟩
  exact congrArg (b • ·) (short_measure (n:=k+3) (t:=t) e p (by omega) hj hjl
    (rfl : p*(r+1)+J = _) hlc (by omega) hL a)

theorem short_support (e : Split (N k) q r) (hp : 1 ≤ p) (t D L : ℕ)
    (hD : D = t+(r+1)-p*(r+1).choose 2) (hL : L = D+1)
    (hj : 0 < J) (hjl : J ≤ L) (hlc : L ≤ p*(r+1)+J) (hd : D < k+3) :
    Submodule.span ℂ (Set.range (orderedMeasure (k+3) (p*(r+1)+J) q r p t D J)) ≤
      support e (Submodule.span ℂ {physicalNative k p}) := by
  obtain ⟨b,hb,he⟩ := short_measured e hp t D L hD hL hj hjl hlc hd
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  have hm := clear_le e t L p (Submodule.subset_span
    (Set.mem_range_self (constantExp q (L-J)+a)))
  rw [he] at hm
  have hx := Submodule.smul_mem _ b⁻¹ hm
  rw [inv_smul_smul₀ hb] at hx
  exact hx

/-- A finite-shell window in the actual coefficient support of the Jain state. -/
theorem grade_le (e : Split (N k) q r) (hp : 1 ≤ p)
    (hn : (p+1)*(r+1)+3 ≤ k+3)
    (hd : t+(r+1)-p*(r+1).choose 2+(r+1)+3 ≤ k+3) :
    Ugrade r p t ≤ support e (Submodule.span ℂ {physicalNative k p}) := by
  let D := t+(r+1)-p*(r+1).choose 2
  let J := max 1 (D+1-p*(r+1))
  have hq : q+1+(r+1) = 2*(k+3) := by
    have h := layout_size e
    unfold N at h
    omega
  rw [Nat.add_mul,Nat.one_mul] at hn
  have hJ : (p+1)*(r+1)+J+2 ≤ k+3 := by
    rw [Nat.add_mul,Nat.one_mul]
    unfold J D
    omega
  have hD : D < k+3 := by unfold D; omega
  exact le_trans (short_span (D:=D) hp rfl hD hJ hq)
    (short_support e hp t D (D+1) rfl rfl (by unfold J; omega)
      (by unfold J; omega) (by unfold J; omega) hD)

theorem low_mem (e : Split (N k) q r) (hp : 1 ≤ p)
    (hn : (p+1)*(r+1)+3 ≤ k+3) {f : P r} (hf : f ∈ U r p)
    (hd : f.totalDegree+(r+1)-p*(r+1).choose 2+(r+1)+3 ≤ k+3) :
    f ∈ support e (Submodule.span ℂ {physicalNative k p}) := by
  rw [← sum_homogeneousComponent f]
  apply Submodule.sum_mem
  intro t ht
  have hh := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  exact grade_le e hp (t:=t) hn (by omega) (component_U t hp hf)

end FQHEResearch.OrderJump
