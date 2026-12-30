import FQHEResearch.ChargedB03Tower

/-! At arbitrary flux, the physical projection tests the full
derivative tower for every ordering of the six particles. -/

namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA01DirectionalQ JainA01OriginalHamiltonian JainA01EllBinding
open JainA01SpectatorLadders JainA01PhysicalPermutations JainA05LocalKernel
open JainA09Internal JainA09Spectator JainA06

variable {N M p : ℕ} {J : Type} [Fintype J]
  (e : Fin (N+1) ≃ Fin 6 ⊕ J) {f : FluxSpace N M}

theorem slice_K (hf : f.val ∈ K N p) (v : J → Fin (M+1)) :
    (slice e v f).val ∈ K 5 p := by
  refine ⟨slice_stats e v hf.1,?_⟩
  intro S hS o ho
  have ha : S.map (inside e) ∈ JainA02PhysicalH0.activeClusters N := by
    simpa [JainA02PhysicalH0.activeClusters] using hS
  have ht := hf.2 _ ha (inside e o) (Finset.mem_map_of_mem _ ho)
  rw [Finset.card_map,slice_relative_iff e S o ho] at ht
  exact ht v

theorem direction_iff (hp : 0 < p) (hf : f.val ∈ K N p) :
    directionalQ e p M (physicalEquiv _ _ f) = 0 ↔
      ∀ v, (slice e v f).val ∈ tower p := by
  rw [directionalQ_zero_iff]
  apply forall_congr'
  intro v
  rw [tower_iff,spectatorExtractH_apply]
  apply forall_congr'
  intro r
  exact iff_of_eq (congrArg (· = 0) (descent_test hp _ (slice_K e hf v) r))

theorem all_towers (hp : 0 < p) (hf : f.val ∈ K N p)
    (hq : ∀ S, QAt p S (physicalEquiv _ _ f) = 0)
    (v : J → Fin (M+1)) : (slice e v f).val ∈ tower p := by
  let S := Finset.univ.map (inside (k:=5) e)
  have hs : S.card = 6 := by simp [S]
  let a := frameFor S hs
  have hc := hq S
  rw [QAt,dif_pos hs,direction_iff _ hp hf] at hc
  have he : Fintype.card {i // i ∉ S} = Fintype.card J := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr a
    rw [Fintype.card_sum] at h1 h2
    omega
  let τ := Fintype.equivOfCardEq he
  let σ := compareFrame a e τ
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)
  have hn : c ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)
  have ht := spectatorExtract_compare a e τ v f
  rw [permFlux_of_parity f hf.1,map_smul] at ht
  apply (Submodule.smul_mem_iff _ hn).mp
  change (c • spectatorExtract e v f : FluxSpace 5 M).val ∈ tower p
  exact (congrArg (fun x : FluxSpace 5 M => x.val ∈ tower p) ht).mpr (hc (v ∘ τ))

end FQHEResearch.SingleHole.Six
