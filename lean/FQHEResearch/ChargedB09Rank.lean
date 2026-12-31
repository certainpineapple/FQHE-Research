import FQHEResearch.ChargedB09Space

/-! The first three probe values already give coordinates on the
singlets visible with at most one promotion through the second shell. -/

namespace FQHEResearch.ChargedB09
open States Module

noncomputable section

def frame (A B C : Sample) : Three →ₗ[ℂ] Sample where
  toFun t := t.1 • A + t.2.1 • B + t.2.2 • C
  map_add' _ _ := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul,RingHom.id_apply]

theorem frame_injective (A B C : Sample)
    (ha : A.1 = (-367500,122500,1085000))
    (hb : B.1 = (-29645000,490000,43190000))
    (hc : C.1 = (-685020000,-493920000,-4938360000)) :
    Function.Injective (frame A B C) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  rintro ⟨x,y,z⟩ hh
  have h := congrArg Prod.fst (LinearMap.mem_ker.mp hh)
  simp only [frame,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.smul_fst,ha,hb,hc,
    Prod.fst_zero] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun u => u.2.1) h
  have h2 := congrArg (fun u => u.2.2) h
  simp only [Prod.fst_add,Prod.snd_add,Prod.fst_zero,Prod.snd_zero,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h0 h1 h2
  apply Prod.ext
  · change x = 0
    linear_combination (-45949/29779750000)*h0 + (1527/106356250)*h1 + (-10397/8508500000)*h2
  apply Prod.ext
  · change y = 0
    linear_combination (-61/10829000000)*h0 + (-113/541450000)*h1 + (67/3094000000)*h2
  · change z = 0
    linear_combination (-37/95295200000)*h0 + (19/14294280000)*h1 + (-23/81681600000)*h2

theorem single_rank {bound : ℕ → Prop} (hb : bound 2) :
    finrank ℂ (first bound) = 3 := by
  let A := sample ordinary (ket ℂ a)
  let B := sample ordinary (ket ℂ b)
  let C := sample (single 2) (ket ℂ c)
  have ha : A ∈ first bound :=
    Submodule.subset_span (Or.inl ⟨_,a_valid,a_highest,ordinary_passes _,rfl⟩)
  have hB : B ∈ first bound :=
    Submodule.subset_span (Or.inl ⟨_,b_valid,b_highest,ordinary_passes _,rfl⟩)
  have hC : C ∈ first bound :=
    Submodule.subset_span (Or.inr ⟨2,_,le_rfl,hb,c_weight,c_highest,single_passes _,rfl⟩)
  have hi := frame_injective A B C visible_a visible_b visible_c
  have hsub : LinearMap.range (frame A B C) ≤ first bound := by
    rintro _ ⟨t,rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ ha)
      (Submodule.smul_mem _ _ hB)) (Submodule.smul_mem _ _ hC)
  have h := Submodule.finrank_mono hsub
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq] at h
  exact le_antisymm (first_upper bound) (by simpa [Three,finrank_prod] using h)

end

end FQHEResearch.ChargedB09
