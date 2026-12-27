import FQHEResearch.JainA05LocalOrders
import FQHEResearch.JainA02TargetClusterOrder

/-! Paper I, §10. Adjoin a single spectator. Each new crossing carries
enough powers to enforce every tested order on clusters meeting it. -/

open MvPolynomial
namespace FQHEResearch.JainA05Extension
open JainA02RelativeIdeal JainA02PhysicalH0 JainA02RelativeOrderExact
open JainA02OffsetScaling JainA02DeltaRelativeMinimum
open JainA05RankStability.Exterior JainA05LocalOrders JainA05Alternant JainA05LocalKernel

variable {N r p : ℕ}

def Orders (p : ℕ) (f : P N) : Prop :=
  ∀ S ∈ activeClusters N, ∀ o ∈ S, f ∈ relativeIdeal o S (cutoff p S.card)

theorem Orders.rename_mem {f : P N} (hf : Orders p f) (σ : Equiv.Perm (Fin (N+1))) :
    Orders p (rename σ f) := by
  intro S hS o ho
  let T := S.map σ.symm.toEmbedding
  have ht : T.card = S.card := Finset.card_map _
  have hs : T ∈ activeClusters N := by simpa [activeClusters,ht] using hS
  have H := hf T hs (σ.symm o) (Finset.mem_map.mpr ⟨o,ho,rfl⟩)
  have hm (i) (hi : i ∈ T) : σ i ∈ S := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    simpa using hj
  simpa only [Equiv.apply_symm_apply,ht] using relative_rename σ hm H

theorem Orders.exchange_mem {f : P N} (hf : Orders p f) : exchange N p f ∈ K N p := by
  refine ⟨exchange_statistics _ _,?_⟩
  intro S hS o ho
  rw [exchange_apply]
  apply Submodule.sum_mem
  intro σ _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hf.rename_mem σ S hS o ho)

abbrev NewSite (N r : ℕ) := Split N 0 r

def last (e : NewSite N r) := outIdx e 0

theorem last_ne (e : NewSite N r) (j) : last e ≠ inIdx e j := idx_ne e _ _

theorem other (e : NewSite N r) (v : Fin (N+1)) (hv : v ≠ last e) :
    ∃ i, inIdx e i = v := by
  obtain ⟨a,rfl⟩ := e.symm.surjective v
  rcases a with j|i
  · rw [show j = 0 by omega] at hv
    exact False.elim (hv rfl)
  · exact ⟨i,rfl⟩

noncomputable def crossing (e : NewSite N r) (a : ℕ) : P N :=
  ∏ i, (X (last e) - X (inIdx e i))^a

noncomputable def base (e : NewSite N r) (p : ℕ) (f : P r) : P N :=
  crossing e (10*p+1) * rename (inIdx e) f

noncomputable def seed (e : NewSite N r) (p L : ℕ) (f : P r) : P N :=
  X (last e)^L * base e p f

theorem crossing_order (e : NewSite N r) (p : ℕ) (S : Finset (Fin (N+1)))
    (hl : last e ∈ S) (hs : 2 ≤ S.card) (o : Fin (N+1)) :
    crossing e (10*p+1) ∈ relativeIdeal o S (cutoff p S.card) := by
  obtain ⟨v,hv,hne⟩ := Finset.exists_mem_ne (show 1 < S.card from hs) (last e)
  obtain ⟨i,rfl⟩ := other e v hne
  have hc : cutoff p S.card ≤ 10*p+1 := by unfold cutoff; split_ifs <;> omega
  rw [relative_order_iff,order_iff_scale_dvd]
  apply dvd_trans (pow_dvd_pow (Polynomial.X : Polynomial (P N)) hc)
  simp only [crossing,map_prod,map_pow,map_sub]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  apply pow_dvd_pow_of_dvd
  rw [centered_scaled_X,centered_scaled_X]
  simp only [collapseCluster, if_pos hl,if_pos hv,add_sub_add_left_eq_sub,← mul_sub]
  exact dvd_mul_right _ _

theorem internal_order (e : NewSite N r) {f : P r} (hf : f ∈ K r p)
    (S : Finset (Fin (N+1))) (hl : last e ∉ S) (hs : S ∈ activeClusters N)
    (o : Fin (N+1)) (ho : o ∈ S) :
    rename (inIdx e) f ∈ relativeIdeal o S (cutoff p S.card) := by
  let T := Finset.univ.filter fun i => inIdx e i ∈ S
  have hT (i) : i ∈ T ↔ inIdx e i ∈ S := by simp [T]
  have he : T.image (inIdx e) = S := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (hT i).mp hi
    · intro h
      obtain ⟨i,rfl⟩ := other e v (by rintro rfl; contradiction)
      exact Finset.mem_image.mpr ⟨i,(hT i).mpr h,rfl⟩
  have hcard : T.card = S.card := by
    rw [← he,Finset.card_image_of_injective _ (inIdx_inj e)]
  obtain ⟨i,rfl⟩ := other e o (by rintro rfl; contradiction)
  have ht : T ∈ activeClusters r := by simpa [activeClusters,hcard] using hs
  rw [← hcard]
  exact relative_rename (inIdx e) (fun j hj => (hT j).mp hj) (hf.2 T ht i ((hT i).mpr ho))

theorem seed_orders (e : NewSite N r) (L : ℕ) {f : P r} (hf : f ∈ K r p) :
    Orders p (seed e p L f) := by
  intro S hs o ho
  apply Ideal.mul_mem_left
  by_cases h : last e ∈ S
  · rw [base,mul_comm]
    exact Ideal.mul_mem_left _ _ (crossing_order e p S h (Finset.mem_filter.mp hs).2.1 o)
  · exact Ideal.mul_mem_left _ _ (internal_order e hf S h hs o ho)

end FQHEResearch.JainA05Extension
