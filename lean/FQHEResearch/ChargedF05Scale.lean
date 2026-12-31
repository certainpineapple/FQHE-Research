import FQHEResearch.ChargedF05Descent

/-! W.9. An invertible orbital rescaling multiplies each slice by
one external factor and rescales the remaining tuple. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow

variable {ℓ m : ℕ}

def scale (c : Fin ℓ → ℂ) : Module.End ℂ (State ℓ m) where
  toFun f x := (∏ j, c (x j)) * f x
  map_add' f g := by funext x; exact mul_add _ _ _
  map_smul' a f := by funext x; exact mul_left_comm _ _ _

def scaled (c : Fin ℓ → ℂ) (S : Sectors ℓ) : Sectors ℓ :=
  fun n => (S n).map (scale c)

theorem scale_inj {c : Fin ℓ → ℂ} (hc : ∀ i, c i ≠ 0) :
    Function.Injective (scale (m:=m) c) := by
  intro f g h
  funext x
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr
    (show ∀ j ∈ Finset.univ, c (x j) ≠ 0 from fun j _ => hc _)) (congrFun h x)

theorem cut_scale (c : Fin ℓ → ℂ) (i : Fin ℓ) (f : State ℓ (m+1)) :
    cut i (scale c f) = c i • scale c (cut i f) := by
  funext x
  change (∏ j, c ((Fin.cons i x : Fin (m+1) → Fin ℓ) j)) * f (Fin.cons i x) =
    c i * ((∏ j, c (x j)) * f (Fin.cons i x))
  rw [Fin.prod_univ_succ,mul_assoc]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem scale_skew (c : Fin ℓ → ℂ) {f : State ℓ m} (hf : Skew _ f) :
    Skew _ (scale c f) := by
  suffices ∀ a : ℂ, Skew _ (a • scale c f) by simpa using this 1
  induction m with
  | zero => intro; trivial
  | succ m ih =>
    cases m with
    | zero => intro; trivial
    | succ m =>
      intro a
      constructor
      · intro i
        rw [map_smul,cut_scale,smul_smul]
        exact ih (hf.cut_mem i) _
      · intro i j
        simp only [map_smul,cut_scale]
        rw [hf.2 i j,map_neg,smul_neg,smul_neg,smul_neg,smul_comm (c i)]

theorem scale_stable (c : Fin ℓ → ℂ) {S : Sectors ℓ} (hs : Stable S) :
    Stable (scaled c S) := by
  rintro m hm _ ⟨f,hf,rfl⟩ i
  rw [cut_scale]
  exact (scaled c S m).smul_mem _ ⟨_,hs _ hm f hf i,rfl⟩

theorem scaled_body {c : Fin ℓ → ℂ} (hc : ∀ i, c i ≠ 0) {S : Sectors ℓ} (hs : Stable S)
    {b : ℕ} {H : Interaction ℓ} (h : H.Selects b (scaled c S)) (hm : m < ℓ)
    {f : State ℓ (m+1)} (hf : Skew _ f) (hd : ∀ i, cut i f ∈ S m) (hout : f ∉ S (m+1)) :
    m+1 ≤ b := by
  apply Interaction.body_lower_bound (scale_stable c hs) h hm (scale_skew c hf)
  · intro i
    rw [cut_scale]
    exact (scaled c S m).smul_mem _ ⟨_,hd i,rfl⟩
  · rintro ⟨g,hg,hgf⟩
    exact hout ((scale_inj hc hgf) ▸ hg)

end FQHEResearch.OrbitalWindow
