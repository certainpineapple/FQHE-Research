import FQHEResearch.ChargedB03Probe
import FQHEResearch.ChargedB03Principal
import FQHEResearch.ChargedB03Continue

/-! The actual six-body kernel implies the local test at a
general coincidence, for odd and even numbers of particles. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02FluxBasis JainA02PhysicalHilbert
open JainA05LocalKernel JainA01OriginalHamiltonian Six

variable {N q m M : ℕ}

theorem extend_six (hN : 6 ≤ N) (ι : Fin 6 ↪ Fin (N+1)) :
    ∃ q : ℕ, ∃ e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1), ∀ i, e.symm (.inl i) = ι i := by
  let S := Finset.univ.map ι
  have hs : S.card = 6 := by simp [S]
  let a : Fin 6 → {i // i ∈ S} := fun i => ⟨ι i,Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
  have ha : Function.Bijective a := by
    refine ⟨fun i j h => ι.injective (congrArg Subtype.val h),?_⟩
    intro i
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp i.prop
    exact ⟨j,Subtype.ext hj⟩
  let b := Equiv.ofBijective a ha
  let d : {i // i ∉ S} ≃ Fin (N-6+1) := Fintype.equivOfCardEq (by
    have he := Fintype.card_congr (partitionS S)
    rw [Fintype.card_sum,Fintype.card_coe,hs,Fintype.card_fin] at he
    rw [Fintype.card_fin]
    omega)
  exact ⟨N-6,(partitionS S).trans (Equiv.sumCongr b.symm d),fun _ => rfl⟩

theorem frozen_line (e : Fin (N+1) ≃ Fin 6 ⊕ Fin (q+1)) (z u : Fin (N+1) → ℂ)
    (c : ℂ) (hz : ∀ i, z (e.symm (.inl i)) = c)
    (hu : ∀ j, u (e.symm (.inr j)) = 0) (Q : P N) :
    line z u Q = line 0 (fun i => u (e.symm (.inl i)))
      (freeze e c (fun j => z (e.symm (.inr j))) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [line,freeze]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,map_mul,hf]
    obtain ⟨i,rfl⟩ := e.symm.surjective i
    cases i with
    | inl i => rw [freeze_in]; simp [line,hz,add_comm]
    | inr j => rw [freeze_out]; simp [line,hu]

theorem physical_probe (hN : 6 ≤ N) {f : FluxSpace N M} (hf : f.val ∈ K N (m+1))
    (hq : ∀ S, QAt (m+1) S (physicalEquiv _ _ f) = 0)
    {Q : P N} (he : f.val = Delta N ^ m * Q) : Probe m Q := by
  intro ι z c hz
  obtain ⟨q,e,hi⟩ := extend_six hN ι
  let y := fun j => z (e.symm (.inr j))
  have hk := residual_K (residual_of_division (p:=m+1) (by omega) hf he)
  have hs := freeze_K e c y hk
  refine ⟨initial (freeze e c y Q),seed_of_K (slice_mem hs 18),?_,?_⟩
  · rw [initial_test hs,continued e c hf hq he]
  intro u hu
  have ho (j) : u (e.symm (.inr j)) = 0 := by
    apply hu
    rintro ⟨i,h⟩
    rw [← hi] at h
    exact Sum.inl_ne_inr (e.symm.injective h)
  rw [initial_eval,frozen_line e z u c (fun i => by rw [hi,hz]) ho]
  simp only [hi,Function.comp_def,y]

end FQHEResearch.SingleHole
