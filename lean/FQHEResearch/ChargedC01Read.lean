import FQHEResearch.ChargedC01Matrix

/-! A single linear measurement works simultaneously on all the
marked constructions, regardless of their number of poles. -/

open Matrix
namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA02RelativeIdeal JainA02FluxBasis Exciton
noncomputable section

variable {r b q p m : ℕ} {S : Finset ℂ} {t : Args r}

def measured (p : ℕ) (S : Finset ℂ) (t : Args r) (e : Frame q r b)
    (Y : Fin b → Row) (l : Read (q+1)) :=
  jet r (fun u => gauge p t u Finset.univ *
    (Matrix.of fun a j => l j (filled p S t u e Y a)).det)

def normalization (p : ℕ) (S : Finset ℂ) (t : Args r) :=
  gauge p t 0 Finset.univ * ∏ i, residueFactor p S t 0 i

theorem normalization_ne (p : ℕ) (S : Finset ℂ) (ht : Function.Injective t) :
    normalization p S t ≠ 0 :=
  mul_ne_zero (gauge_ne p ht _) (Finset.prod_ne_zero_iff.mpr fun _ _ => residue_nonzero p S ht _)

theorem read_matching (p : ℕ) (ht : Function.Injective t) (hs : ∀ i, t i ∈ S)
    (e : Frame q r b) (Y : Fin b → Row) (l : Read b) :
    measured p S t e Y (columns e t l) =
      normalization p S t * (lowerBlock p S t 0 Y l).det := by
  have hr := ((gauge_reg p t Finset.univ).mul
    (reg_prod Finset.univ (fun i u => residueFactor p S t u i)
      (fun i _ => regular_residue p S t i))).mul (lower_reg p S t Y l)
  refine Eq.trans ?_ (jet_top hr)
  apply congrArg (jet r)
  funext u
  rw [marked_matrix p ht hs]
  ring

theorem read_missing (p : ℕ) (t : Args r) (e : Frame q r b) (Y : Fin b → Row)
    (l : Read (q+1)) {z : ℂ} (hz : z ∈ S) (ht : ∀ i, z ≠ t i)
    (j : Fin (q+1)) (hj : l j = residue z) : measured p S t e Y l = 0 := by
  classical
  have h (u : Args r) : (Matrix.of fun a j => l j (filled p S t u e Y a)).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro a
    rw [Matrix.of_apply,hj,filled]
    apply residue_away
    cases marks e a with
    | none => exact hz
    | some i => exact Finset.mem_erase.mpr ⟨ht i,hz⟩
  simp only [measured,h,mul_zero]
  exact map_zero _

def reader (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1) (l : Read (q+1)) : P q →ₗ[ℂ] ℂ :=
  (read_minor hp hm l).choose.comp (LinearMap.mul ℂ (P q) (denom q S))

theorem realize_full (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1) (hr : r ≤ m) (hs : 0 ∉ S)
    (t : Args r) (e : Frame q r b) (Y : Fin b → Row)
    (hy : ∀ i, Y i ∈ chargedOriginalRowSpace (m-r) ((p*q+r:ℕ):ℂ)) :
    ∃ f ∈ (U q p ⊓ FluxSpace q (p*q+m) : Submodule ℂ (P q)),
      Extracts (jet r) (state p S t (marks e) (dataRows e Y)) (denom q S * f) ∧
      ∀ l, reader hp hm l f = measured p S t e Y l := by
  have hd : 1 ≤ p*q := Nat.mul_pos hp (by omega)
  have h (u : Args r) (a) : filled p S t u e Y a ∈ Shell p (m+S.card) q := by
    apply cleared_mem hd hr
    simp only [marks,dataRows,Function.comp_apply]
    cases e a with
    | inl i => simp
    | inr i => exact fun _ => hy i
  have hc (u) : state p S t (marks e) (dataRows e Y) u ∈ FluxSpace q (p*q+m+S.card) := by
    rw [Nat.add_assoc]
    exact Submodule.smul_mem _ _ (ordinary_flux hp hm (ordinary_mem hp hm _ (h u)))
  obtain ⟨f,hf,he⟩ := divide_state hp hs t (marks_distinct e) _ hc
  refine ⟨f,hf,he,fun l => ?_⟩
  change (read_minor hp hm l).choose (denom q S * f) = _
  rw [he,measured]
  apply congrArg (jet r)
  funext u
  rw [state,map_smul,smul_eq_mul]
  exact congrArg (gauge p t u Finset.univ * ·) ((read_minor hp hm l).choose_spec _ (h u))

theorem realize (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1) (hr : r ≤ m) (hs : 0 ∉ S)
    (t : Args r) (e : Frame q r b) (Y : Fin b → Row)
    (hy : ∀ i, Y i ∈ chargedOriginalRowSpace (m-r) ((p*q+r:ℕ):ℂ)) :
    ∃ f ∈ (U q p ⊓ FluxSpace q (p*q+m) : Submodule ℂ (P q)),
      ∀ l, reader hp hm l f = measured p S t e Y l := by
  obtain ⟨f,hf,_,he⟩ := realize_full hp hm hr hs t e Y hy
  exact ⟨f,hf,he⟩

end
end FQHEResearch.ChargedC01
