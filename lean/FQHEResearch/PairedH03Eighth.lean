import FQHEResearch.PairedH03Readout
import FQHEResearch.JainA05PairResidual

/-! Eighth-power two-center divisibility for each summand of (R.17). -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02GroupingShiftBridge
open JainA05PairMap JainA02FirstPairPhysical PairedH01

variable {N a c k s : ℕ} {f : Fin (N+1) → PairVar k s}

def Eighth (p : P N) : Prop :=
  ∀ {k s : ℕ} (f : Fin (N+1) → PairVar k s), Paired f →
    ∀ i j : Fin k, i ≠ j →
      (X (Sum.inl j) - X (Sum.inl i) : RPoly k s)^8 ∣ rename f p

theorem in_both (e : Coloring N a c) (hf : Paired f)
    (hn : rename f (core e) ≠ 0) (i : Fin k) :
    (∃ u ∈ LeftGroup e, f u = Sum.inl i) ∧ (∃ v ∈ (LeftGroup e)ᶜ, f v = Sum.inl i) := by
  letI : NoZeroDivisors (RPoly k s) := rpoly_noZeroDivisors k s
  rw [core,map_mul,map_pow,mul_ne_zero_iff,pow_ne_zero_iff (by decide : 3 ≠ 0),
    square_nonzero,square_nonzero] at hn
  obtain ⟨u,v,huv,he⟩ := card_eq_two.mp (hf.center i)
  have hu : f u = Sum.inl i := (mem_filter.mp
    (show u ∈ preFiber f (Sum.inl i) by rw [he]; simp)).2
  have hv : f v = Sum.inl i := (mem_filter.mp
    (show v ∈ preFiber f (Sum.inl i) by rw [he]; simp)).2
  by_cases h : u ∈ LeftGroup e
  · exact ⟨⟨u,h,hu⟩,v,mem_compl.mpr (fun h' => huv (hn.1 h h' (hu.trans hv.symm))),hv⟩
  · have h' : v ∈ LeftGroup e := by
      by_contra hh
      exact huv (hn.2 (mem_compl.mpr h) (mem_compl.mpr hh) (hu.trans hv.symm))
    exact ⟨⟨v,h',hv⟩,u,mem_compl.mpr h,hu⟩

theorem core_eighth (e : Coloring N a c) : Eighth (core e) := by
  intro k s f hf i j hij
  by_cases hn : rename f (core e) = 0
  · rw [hn]; exact dvd_zero _
  obtain ⟨⟨u,hu,eu⟩,v,hv,ev⟩ := in_both e hf hn i
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := in_both e hf hn j
  have hux : u ≠ x := fun h => hij (Sum.inl.inj (eu.symm.trans ((congrArg f h).trans ex)))
  have hvy : v ≠ y := fun h => hij (Sum.inl.inj (ev.symm.trans ((congrArg f h).trans ey)))
  have hd := map_dvd (rename (R:=ℂ) f) (mul_dvd_mul
    (pow_dvd_pow_of_dvd (squareDelta_dvd _ hu hx hux) 3) (squareDelta_dvd _ hv hy hvy))
  simp only [map_mul,map_pow,map_sub,rename_X,eu,ev,ex,ey] at hd
  rw [core,map_mul,map_pow,show (8:ℕ) = 2*3+2 by decide,pow_add,pow_mul]
  exact hd

theorem average_eighth (q : Poly (PairVar a c)) : Eighth (average N q) := by
  intro k s f hf i j hij
  rw [average,map_sum]
  apply Finset.dvd_sum
  intro e _
  rw [seed,map_mul]
  exact dvd_mul_of_dvd_left (core_eighth e f hf i j hij) _

end FQHEResearch.PairedH03
