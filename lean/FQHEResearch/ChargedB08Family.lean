import FQHEResearch.ChargedB08Detector
import FQHEResearch.ChargedB08Tails

/-! Simultaneous separation of all one-promotion descendants,
including linear combinations with the full ordinary exterior power. -/

namespace FQHEResearch.Promotion
open Exciton

variable {p m q n : ℕ}

abbrev Data (m q n : ℕ) := chargedLiteralExterior m (q+1) × (Fin n → Index m q → ℂ)

noncomputable def block (p m : ℕ) (j : ℕ) (x : Index m q → ℂ) : State q :=
  ∑ S, x S • tower p m (tailRows (p*q) S) j

noncomputable def family (p m q n : ℕ) : Data m q n →ₗ[ℂ] State q where
  toFun v := chargedPowerLiteralProjection p m q v.1 + ∑ j, block p m j.val (v.2 j)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,block,add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,block,smul_add,
      Finset.smul_sum,smul_smul,smul_eq_mul,RingHom.id_apply]

theorem family_injective (hp : 1 ≤ p) (hn : m+n+4 ≤ q+1) :
    Function.Injective (family p m q n) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  rintro ⟨x,y⟩ hv
  change chargedPowerLiteralProjection p m q x + ∑ j, block p m j.val (y j) = 0 at hv
  have hy : y = 0 := by
    classical
    by_contra ne
    let A := Finset.univ.filter fun j => y j ≠ 0
    have ha : A.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image A Fin.val ha
    obtain ⟨S,hs⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hj).2
    obtain ⟨L,h₀,h₁,h₂⟩ := detect (q:=q) (m:=m) (j:=j.val) hp (by omega) (tailTest S)
    have hz : L (chargedPowerLiteralProjection p m q x) = 0 := h₀ ⟨x,rfl⟩
    have hb (i : Fin n) (hi : i ≠ j) : L (block p m i.val (y i)) = 0 := by
      by_cases hc : y i = 0
      · simp [hc,block]
      have hle := hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
      have hlt : i.val < j.val := lt_of_le_of_ne hle (fun e => hi (Fin.ext e))
      rw [block,map_sum]
      apply Finset.sum_eq_zero
      intro T _
      rw [map_smul,h₂ i.val hlt _ (tail_in _ _),smul_zero]
    have h := congrArg L hv
    rw [map_add,hz,zero_add,map_sum,map_zero,Finset.sum_eq_single j
      (fun i _ hi => hb i hi) (by simp)] at h
    rw [block,map_sum] at h
    simp only [map_smul,fun T => h₁ _ (tail_in (p*q) T),tail_read,smul_eq_mul,
      mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
    exact (mul_ne_zero hs (factor_ne _)) h
  subst y
  simp [block] at hv
  have hx := chargedPowerLiteralProjection_injective p m q hp (by omega)
    (hv.trans (map_zero _).symm)
  rw [hx]
  rfl

end FQHEResearch.Promotion
