import FQHEResearch.ChargedB09Bands

/-! Relate the X.22 shell rows to the projected spinor coordinates
in the physical cut. Only the reverse inclusion at depths one and
two is needed for the obstructions. -/

namespace FQHEResearch.ChargedB09
open Promotion (band Mode mode_mem)

noncomputable def layers (d : ℕ) : Submodule ℂ Operator :=
  Submodule.span ℂ {R | ∃ l i, l ≤ d ∧ i < 4+2*l ∧ R = (orbital l i).op}

theorem orbital_mem {d l i : ℕ} (hl : l ≤ d) (hi : i < 4+2*l) :
    (orbital l i).op ∈ layers d :=
  Submodule.subset_span ⟨l,i,hl,hi,rfl⟩

theorem shell_mem (z : ℤ) {d D : ℕ} (hd : d ≤ D) (r : ℕ)
    (hr : (shells d z).valid r = true) : ((shells d z).value r).op ∈ layers D := by
  simp only [shells,Bool.and_eq_true,decide_eq_true_eq] at hr
  apply orbital_mem (hr.1.1.trans hd)
  omega

theorem mode_mem_band (z : ℤ) {d D : ℕ} (hd : d ≤ D) (r : ℕ)
    (hr : (modes d z).valid r = true) : ((modes d z).value r).op ∈ band 14 3 D := by
  simp only [modes,Bool.and_eq_true,decide_eq_true_eq] at hr
  let v := ((r:ℤ)+z).toNat
  let w : Mode 3 := ⟨3+d-v,v,d-r,r,by dsimp [v]; omega⟩
  have hw : w.depth = d := Nat.sub_add_cancel hr.1.1
  change (spinor d w.b w.v).op ∈ _
  have he := spinor_eq w
  rw [hw] at he
  rw [he]
  exact Submodule.smul_mem _ _ (mode_mem w (hw.trans_le hd))

theorem pure_mem {l i D : ℕ} (h : l ≤ 3) (hl : l ≤ D) (hi : i < 4+2*l) :
    (orbital l i).op ∈ band 14 3 D := by
  have he := List.all_eq_true.mp pure_checked l (List.mem_range.mpr (by omega))
  exact agrees_mem (List.all_eq_true.mp he i (List.mem_range.mpr hi)) _
    (mode_mem_band _ hl)

theorem low_layers {d : ℕ} (hd : d ≤ 2) : band 14 3 d = layers d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    have hb := w.balance
    have ht : w.depth = w.a + w.b := rfl
    have ha := List.all_eq_true.mp raw_checked w.depth (List.mem_range.mpr (by omega))
    have hc := List.all_eq_true.mp ha w.b (List.mem_range.mpr (by omega))
    have he := List.all_eq_true.mp hc w.v (List.mem_range.mpr (by omega))
    have hm := agrees_mem he (layers d) (shell_mem _ hw)
    rw [spinor_eq] at hm
    exact ((layers d).smul_mem_iff (normalization_ne _)).mp hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,i,hl,hi,rfl⟩
    exact pure_mem (by omega) hl hi

end FQHEResearch.ChargedB09
