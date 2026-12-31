import FQHEResearch.PairedH03ProbeProduct
import FQHEResearch.PairedH03SixResponse
import FQHEResearch.PairedH03LocalRows
import FQHEResearch.PairedH03OrdinaryOrders

/-! The local graph calculation supplies the contact row after the two
possible placements of the last two particles have been summed. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02TargetClusterOrder JainA05LocalOrders

variable {N : ℕ} {r : Sites N} {t : ℂ} {ρ : Fin (N+1) → Fin (N+1)}
  {F G : P N}

open Graph

variable {a b : ℕ}

theorem options_probe (h : options (C (t/2-1)) (X (r 0)) (X (r 2))
    (X (r 4)) (X (r 5)) F) : F ∈ probe r t := by
  let z : P N := C (t/2-1)
  rcases h with h|h|h
  · rw [h]; exact Submodule.zero_mem _
  · refine ⟨(1+z)*C (1/2),2*(1+z),-2,third_row t,?_⟩
    rw [h,local3_sum]
    simp [jet,z]
  refine ⟨z*(1+z),8*(1+z)^2+4*z*(1+z),0,fourth_row t,?_⟩
  rw [h,local4_sum]
  simp [jet,z]

theorem local_read (e : Coloring N a b) (h : TwoPairs r ρ) :
    Reads (r.trans e.toEmbedding) ((rename ρ).toRingHom ∘ tagVars e)
      (X (r 0)) (X (r 2)) (X (r 4)) (X (r 5)) := by
  intro i
  fin_cases i <;> simp [tagVars,h.w₀,h.w₁,h.v₀,h.v₁,h.x,h.y]

theorem local_flip (e : Coloring N a b) (h : TwoPairs r ρ) :
    Reads (r.trans e.toEmbedding) ((rename (ρ ∘ flip r)).toRingHom ∘ tagVars e)
      (X (r 0)) (X (r 2)) (X (r 5)) (X (r 4)) := by
  intro i
  fin_cases i <;> simp [tagVars,flip,Equiv.swap_apply_def,r.injective.eq_iff,
    h.w₀,h.w₁,h.v₀,h.v₁,h.x,h.y]

theorem local_response (t : ℂ) (e : Coloring N a b) (h : TwoPairs r ρ)
    (hc : 3 ≤ ((cluster r).map e.toEmbedding ∩ blueSet a b).card) :
    let T := (cluster r).map e.toEmbedding
    readSum r ρ (paint (C (t/2-1)) (tagVars e) T (T ∩ blueSet a b)) ∈ probe r t := by
  have he : (cluster r).map e.toEmbedding = six (r.trans e.toEmbedding) := by
    rw [cluster,map_map,six_map]
  dsimp only
  apply options_probe
  unfold readSum
  change options _ _ _ _ _ ((rename ρ).toRingHom _ + (rename (ρ ∘ flip r)).toRingHom _)
  rw [paint_map,paint_map]
  let B := (cluster r).map e.toEmbedding ∩ blueSet a b
  have hb : B ⊆ six (r.trans e.toEmbedding) := by rw [← he]; exact inter_subset_left
  have hg := Graph.response (C (t/2-1)) (local_read e h) (local_flip e h) hb hc
  rw [← he] at hg
  simpa using hg

end FQHEResearch.PairedH03
