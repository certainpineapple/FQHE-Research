import FQHEResearch.LaughlinE03Entries
import FQHEResearch.LaughlinE03Choose

/-! Triangular recovery of the whole filtered space in the quotient. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open PowerSeries Equiv

variable {s a b m : ℕ}

private theorem recover_sorted (hs : s+1 = a+b) (hb : 0 < b) (hm : m = 2*a+b-2)
    (V : Submodule ℂ (Q s m)) (hV : ∀ k, coeff _ k (grid s a m).det ∈ V)
    (u : Fin a → ℕ) (hu : Monotone u) (hle : ∀ i, u i ≤ s)
    (ih : ∀ v : Fin a → ℕ, code s v < code s u → (∀ i, v i ≤ s) →
      ∏ i, label s m (v i) ∈ V) : ∏ i, label s m (u i) ∈ V := by
  by_cases hd : diag s (heights s u) = 0
  · rw [diag_zero hs hb hm u hu hd]; exact V.zero_mem
  let ρ := (shuffle u hle hu).trans finSumFinEquiv.symm
  have he : assignment ρ = shuffle u hle hu := by ext; simp [assignment,ρ]
  have ht : topShift (assignment ρ) = heights s u := by rw [he, top_shuffle]
  have hw : botShift (assignment ρ) = u := by rw [he, bot_shuffle]
  have hf : Fits (assignment ρ) := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro r
      rw [he]
      exact Nat.le_add_right _ _
    · intro i
      rw [he]
      exact Nat.le_add_right _ _
    · rw [ht]; exact heights_bound _
    · rw [hw]; exact hle
  let k := code a (heights s u)
  have hsum := hV k
  rw [grid_det, map_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ ρ)] at hsum
  have hrest : ∑ σ ∈ Finset.univ.erase ρ, coeff (Q s m) k (term m σ) ∈ V := by
    apply V.sum_mem
    intro σ hσ
    by_cases hz : term m σ = 0
    · rw [hz, map_zero]; exact V.zero_mem
    have h := fit_term hz
    rw [term_coeff σ h]
    split
    · next heq =>
      apply V.smul_mem
      refine ih _ (lt_of_not_ge fun hge => ?_) h.bot_le
      have hr := rigid u hu hle _ h.toAdmissible heq.le hge
      rw [← he] at hr
      exact (Finset.mem_erase.mp hσ).1 (Equiv.ext fun i =>
        finSumFinEquiv.injective (DFunLike.congr_fun hr i))
    · exact V.zero_mem
  have ht' := (V.add_mem_iff_right hrest).mp hsum
  rw [term_coeff ρ hf, hw, ht, if_pos rfl] at ht'
  have hn := amp_ne ρ (by rwa [ht])
  simpa only [inv_smul_smul₀ hn] using V.smul_mem (amp ρ)⁻¹ ht'

theorem recover (hs : s+1 = a+b) (hb : 0 < b) (hm : m = 2*a+b-2)
    (V : Submodule ℂ (Q s m)) (hV : ∀ k, coeff _ k (grid s a m).det ∈ V)
    (u : Fin a → ℕ) (hle : ∀ i, u i ≤ s) : ∏ i, label s m (u i) ∈ V := by
  induction u using (measure (code (n := a) s)).wf.induction with
  | h u ih =>
    have ht := recover_sorted hs hb hm V hV (u ∘ Tuple.sort u) (Tuple.monotone_sort u)
      (fun i => hle _) (fun v hv => ih v (by rw [code_perm] at hv; exact hv))
    rw [← Equiv.prod_comp (Tuple.sort u) (fun i => label s m (u i))]
    exact ht

theorem grid_lower (hs : s+1 = a+b) (ha : 2 ≤ 2*a+b) (hb : 0 < b) (hm : m = 2*a+b-2)
    (V : Submodule ℂ (Q s m)) [Module.Finite ℂ V]
    (hV : ∀ k, coeff _ k (grid s a m).det ∈ V) :
    (a+b).choose a ≤ Module.finrank ℂ V := by
  have h := matched_bound a b (by omega) (by omega)
  rw [show a+b-1 = s by omega, ← hm] at h
  refine h.trans (Submodule.finrank_mono ?_)
  rw [proj, LinearMap.range_comp, Submodule.range_subtype, fil, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  change bar s m (word s a u) ∈ V
  rw [word, map_prod]
  exact recover hs hb hm V hV (fun i => (u i).val) (fun i => Nat.le_of_lt_succ (u i).isLt)

end FQHEResearch.LaughlinE03