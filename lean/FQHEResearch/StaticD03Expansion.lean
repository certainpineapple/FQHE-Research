import FQHEResearch.StaticD03Layer

/-! Completeness of the angular occupation sector, including the LLL
constraint. Pure inputs only need the bottom layer. -/

namespace FQHEResearch.StaticD03.Chart
open Plane MvPolynomial
noncomputable section

variable {n l d : ℕ} {ι : Type} [Fintype ι] {u : ι → Word (n+1)} {F : Wave (n+1)}

theorem wave_add (p : ℕ) (u : ι → Word (n+1)) (x y : ι → ℝ) :
    wave p u (x+y) = wave p u x + wave p u y := by
  funext b
  simp only [wave, superpose, signed, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]

theorem no_layer (h : Below 0 F) : F = 0 := funext fun b => h b (Nat.zero_le _)

theorem Basis.span (hu : Basis l d u) (hs : Statistics l F) (hd : Degree d F)
    (hr : RealWave F) : ∃ x, wave (l+1) u x = F := by
  suffices ∀ k : ℕ, ∀ G : Wave (n+1), Statistics l G → Degree d G → RealWave G →
      Below k G → ∃ x, wave (l+1) u x = G from
    this (n+2) F hs hd hr (fun b hb => absurd (bars_bound b) (by omega))
  intro k
  induction k with
  | zero => exact fun G _ _ _ h => ⟨0, (wave_zero _ _).trans (no_layer h).symm⟩
  | succ k ih =>
    intro G hg hd' hr' ht
    let x := layer u G k
    have hs' : Statistics l (G - wave (l+1) u x) := by
      intro i j hij b
      rw [Pi.sub_apply, map_sub, hg i j hij, wave_statistics l u _ i j hij,
        Pi.sub_apply, mul_sub]
    have hd'' : Degree d (G - wave (l+1) u x) := fun b =>
      (hd' b).sub (wave_degree (l+1) u hu.degree x b)
    have hr'' : RealWave (G - wave (l+1) u x) := by
      intro b
      rw [Pi.sub_apply, map_sub, hr' b, wave_real _ _ _ b]
    obtain ⟨y,hy⟩ := ih _ hs' hd'' hr'' (lower_layer hu hg hd' hr' ht)
    exact ⟨y+x, by rw [wave_add, hy, sub_add_cancel]⟩

theorem bars_eq_zero (b : Pattern (n+1)) : bars b = 0 ↔ b = fun _ => false := by
  rw [bars, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [funext_iff]

omit [Fintype ι] in
theorem layer_low (u : ι → Word (n+1)) (F : Wave (n+1)) :
    Low (lowest u) (layer u F 0) := by
  intro i hi
  by_contra hn
  exact hi (fun j => congrFun ((bars_eq_zero _).mp (layer_support hn)) j)

theorem Basis.pure_wave (hu : Basis l d u) {f : P (n+1)} (hs : Statistics l (Plane.pure f))
    (hd : Degree d (Plane.pure f)) (hr : RealWave (Plane.pure f)) :
    wave (l+1) u (layer u (Plane.pure f) 0) = Plane.pure f := by
  have ht : Below 1 (Plane.pure f) := by
    intro b hb
    exact if_neg fun he => (Nat.ne_of_gt hb) ((bars_eq_zero b).mpr he)
  exact (sub_eq_zero.mp (no_layer (lower_layer hu hs hd hr ht))).symm

end
end FQHEResearch.StaticD03.Chart