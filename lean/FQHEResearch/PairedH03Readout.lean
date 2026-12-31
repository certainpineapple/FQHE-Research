import FQHEResearch.PairedH03Colors

/-! Every surviving coloring gives the same pair readout, including its sign. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

variable {N a c s : ℕ} (e : Coloring N a c) (E : Fin c ≃ PairVar a s)

def merge : Fin (N+1) → PairVar a s := join E ∘ e

theorem core_own : rename (merge e E) (core e) ≠ 0 := by
  rw [core_ne_iff]
  constructor
  · intro i j h
    simpa [leftFn,merge,join] using h
  · intro i j h
    simpa [rightFn,merge,join] using h

theorem crossed (u : Coloring N a c) (h : rename (merge e E) (core u) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin a), ∃ τ : Equiv.Perm (Fin c),
      merge e E ∘ u.symm = join E ∘ (Equiv.sumCongr σ τ) := by
  obtain ⟨hl,hr⟩ := (core_ne_iff _ _).mp h
  let τ := Equiv.ofBijective (E.symm ∘ rightFn u (merge e E))
    (Finite.injective_iff_bijective.mp (E.symm.injective.comp hr))
  have ht (j) : rightFn u (merge e E) j = E (τ j) := (E.apply_symm_apply _).symm
  have h' (i : Fin a) : ∃ k, leftFn u (merge e E) i = Sum.inl k := by
    cases hx : leftFn u (merge e E) i with
    | inl k => exact ⟨k,rfl⟩
    | inr t =>
      obtain ⟨j,hj⟩ := (τ.trans E).surjective (.inr t)
      have he : u.symm (.inl i) = u.symm (.inr j) :=
        unique_single (e:=e) (E:=E) hx ((ht j).trans hj)
      cases u.symm.injective he
  choose g hg using h'
  have hi : Function.Injective g := by
    intro i j he
    apply hl
    rw [hg,hg,he]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),τ,?_⟩
  funext x
  cases x with
  | inl i => exact hg i
  | inr j => exact ht j

theorem same_readout (u : Coloring N a c) (h : rename (merge e E) (core u) ≠ 0)
    {q : Poly (PairVar a c)} (hq : separate q) :
    rename (merge e E) (seed u q) = rename (merge e E) (seed e q) := by
  obtain ⟨σ,τ,he⟩ := crossed e E u h
  let r := u.trans (Equiv.sumCongr σ τ)
  let π := e.trans r.symm
  have hf : merge e E ∘ π = merge e E := by
    funext i
    have hi := congrFun he ((Equiv.sumCongr σ τ).symm (e i))
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at hi
    exact hi
  have hp : π.symm.trans e = r := by ext i; simp [π]
  rw [← seed_gauge u σ.symm τ.symm hq]
  change rename (merge e E) (seed r q) = _
  rw [← hp, ← seed_permute, rename_rename, hf]

theorem average_readout {q : Poly (PairVar a c)} (hq : separate q) :
    ∃ k : ℕ, 0 < k ∧ rename (merge e E) (average N q) =
      k • (rename (merge e E) (core e) * rename (join E) q) := by
  classical
  let U := univ.filter fun u : Coloring N a c => rename (merge e E) (core u) ≠ 0
  refine ⟨U.card,card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,core_own e E⟩⟩,?_⟩
  rw [average, map_sum, ← sum_subset (subset_univ U) (fun u _ hu => by
    have hz : rename (merge e E) (core u) = 0 := by simpa [U] using hu
    rw [seed,map_mul,hz,zero_mul])]
  rw [sum_congr rfl (fun u hu => same_readout e E u (mem_filter.mp hu).2 hq),sum_const,
    seed,map_mul,rename_rename]
  congr 4
  funext i
  simp [merge]

end FQHEResearch.PairedH03
