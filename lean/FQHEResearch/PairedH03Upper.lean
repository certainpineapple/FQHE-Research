import FQHEResearch.PairedH03Active

/-! The upper bound of (V.5) for the full disk kernel. A linear test per
allowed shape detects every nonzero state at one of its leading values. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02GroupingShiftBridge JainA02FiveShiftFactors
open JainA02CompactPairing JainA02MaximalPairs JainA05LocalKernel JainA05PairMap

variable {N k s j R χ : ℕ} {p : P N} {q : Shape} {t : ℂ}

theorem detector_exists (N χ j : ℕ) (q : Shape) :
    ∃ L : P N →ₗ[ℂ] target q χ j, ∀ p, Detected p q χ j → L p ≠ 0 := by
  classical
  by_cases h : Nonempty (Reading N q)
  · obtain ⟨e⟩ := h
    obtain ⟨V,hV⟩ := Submodule.exists_isCompl (target q χ j)
    let D := Submodule.linearProjOfIsCompl _ _ hV
    refine ⟨D.comp (extract e χ),fun p hp => ?_⟩
    obtain ⟨hx,hn⟩ := hp.2 e
    let x : target q χ j := ⟨_,hx⟩
    change D x.val ≠ 0
    rw [show D x.val = x from Submodule.linearProjOfIsCompl_apply_left hV x]
    exact fun hz => hn (congrArg Subtype.val hz)
  exact ⟨0,fun _ hp => (h hp.1).elim⟩

theorem detector_rank {V : Type} [AddCommGroup V] [Module ℂ V]
    {I : Type} [Fintype I] (W : I → Type) [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, Module.Finite ℂ (W i)]
    (D : ∀ i, V →ₗ[ℂ] W i) (h : ∀ x, x ≠ 0 → ∃ i, D i x ≠ 0) :
    Module.finrank ℂ V ≤ ∑ i, Module.finrank ℂ (W i) := by
  have hi : Function.Injective (LinearMap.pi D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    obtain ⟨i,hi⟩ := h x hn
    exact hi (congrFun hx i)
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

theorem disk_layer_upper (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    Module.finrank ℂ (disk N (blockDegree (N+1) j) t) ≤
      ∑ q ∈ layers (penalty t) (N+1) j, layerCount (penalty t) j q := by
  classical
  let V := disk N (blockDegree (N+1) j) t
  let S := layers (penalty t) (N+1) j
  let W := fun q : S => target q.val (penalty t) j
  letI (q : S) : Module.Finite ℂ (W q) := (triple_dimension _ _ _ _).1
  choose D hD using detector_exists N (penalty t) j
  have hi : ∀ x : V, x ≠ 0 → ∃ q : S, ((D q.val).comp V.subtype) x ≠ 0 := by
    intro x hx
    have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
    obtain ⟨q,hq,hp⟩ := active_layer x.prop hn hm hj ht
    exact ⟨⟨q,hq⟩,hD q x.val hp⟩
  apply (detector_rank (fun q : S => ↥(W q)) (fun q => (D q.val).comp V.subtype) hi).trans
  rw [sum_subtype S (p:=fun q => q ∈ S) (fun _ => Iff.rfl)]
  apply le_of_eq
  apply sum_congr rfl
  intro q _
  obtain ⟨hs,hc⟩ := mem_layers.mp q.prop
  apply target_dim _ hc
  rcases Shape.remaining hm hs (hc.trans hj) with h|h
  · exact Or.inl h.1
  exact Or.inr h.2.1

theorem disk_upper (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    Module.finrank ℂ (disk N (blockDegree (N+1) j) t) ≤
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  rw [← low_layer_sum hm hj t]
  exact disk_layer_upper hm hj ht

theorem electron_upper (p : ℕ) (hm : Large (N+1) R) (hj : j ≤ R) (ht : t ≠ 0) :
    Module.finrank ℂ (electron N p (blockDegree (N+1) j) t) ≤
      count false (N+1) j + if t = critical then count true (N+1) j else 0 := by
  rw [electron_dim]
  exact disk_upper hm hj ht

end FQHEResearch.PairedH03
