import FQHEResearch.JainA10SeparationHermite
import FQHEResearch.JainA10SeparationRecenter

/-! Two distinct poles remove all terms in (A.11). This gives the
matrix proof independently of the direct elimination in Jets. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section

variable {ι : Type*} [Fintype ι] {a d q r : ℕ} {w : Fin (q+1) → ℂ}

theorem zero_groups {z : ι → ℂ} (hz : Function.Injective z)
    (ha : a = Fintype.card ι * r) (hd : a ≤ d) (hr : r ≤ d)
    (g : ι → ℂ[X]) (hg : ∀ i, g i ∈ jetSpace d r (z i))
    (h : X^a ∣ ∑ i, g i) : ∀ i, g i = 0 := by
  choose b hb using fun i => jetSpace_iff.mp (hg i)
  let c : ι × Fin r → ℂ := fun u => b u.1 u.2
  simp_rw [hb] at h
  have hc := recover_columns hz ha hd hr c h
  intro i
  rw [hb]
  apply Finset.sum_eq_zero
  intro j _
  have he : b i j = 0 := congrFun hc (i,j)
  rw [he,map_zero,zero_mul]

theorem nonpolar {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ x) : 1+pole x*y ≠ 0 := by
  have h : 1+pole x*y = 1-y/x := by rw [pole,div_eq_mul_inv]; ring
  rw [h]
  exact sub_ne_zero.mpr fun he => hy (by simpa using (div_eq_iff hx).mp he.symm)

theorem remove_others (hw : Function.Injective w) (hd : (q+1)*r ≤ d)
    (g : Fin (q+1) → ℂ[X]) (hg : ∀ i, g i ∈ jetSpace d r (w i))
    (h : Fin (q+1)) (hn : w h ≠ 0)
    (hp : X^(q*r) ∣ (∑ i, g i).comp (C (pole (w h))+X)) :
    ∀ i, i ≠ h → g i = 0 := by
  rw [Nat.succ_mul] at hd
  let s := pole (w h)
  let I := {i : Fin (q+1) // i ≠ h}
  let z : I → ℂ := fun i => chart s (w i.val)
  have hs (i : I) : 1+s*w i.val ≠ 0 := nonpolar hn (hw.ne i.prop)
  have hz : Function.Injective z := by
    intro i j he
    have hx := chart_diff (hs i) (hs j)
    rw [show chart s (w i.val) = chart s (w j.val) from he, sub_self] at hx
    have he' := (div_eq_iff (mul_ne_zero (hs i) (hs j))).mp hx.symm
    apply Subtype.ext
    apply hw
    exact sub_eq_zero.mp (by simpa using he')
  have hcard : Fintype.card I = q := by
    have he := Fintype.card_congr (Equiv.optionSubtypeNe h)
    simp only [Fintype.card_option,Fintype.card_fin] at he
    exact Nat.add_right_cancel he
  let G : I → ℂ[X] := fun i => (g i.val).comp (C s+X)
  have hG (i : I) : G i ∈ jetSpace d r (z i) := shift_space (hs i) (by omega) (hg _)
  have hsum : X^(q*r) ∣ ∑ i, G i := by
    rw [Fintype.sum_eq_add_sum_subtype_ne g h,add_comp,sum_comp] at hp
    exact (dvd_add_right (shift_polar hn hd (hg h))).mp hp
  have hzero := zero_groups hz (by rw [hcard] : q*r = Fintype.card I*r)
    (by omega) (by omega) G hG hsum
  intro i hi
  apply shift_injective s
  exact (hzero ⟨i,hi⟩).trans zero_comp.symm

theorem two_poles (hq : 1 ≤ q) (hw : Function.Injective w) (hn : ∀ i, w i ≠ 0)
    (hd : (q+1)*r ≤ d) (g : Fin (q+1) → ℂ[X]) (hg : ∀ i, g i ∈ jetSpace d r (w i))
    (hp : ∀ h, X^(q*r) ∣ (∑ i, g i).comp (C (pole (w h))+X)) :
    ∀ i, g i = 0 := by
  let j : Fin (q+1) := ⟨1, by omega⟩
  intro i
  by_cases hi : i = 0
  · subst i
    exact remove_others hw hd g hg j (hn j) (hp j) _ (by simp [j,Fin.ext_iff])
  · exact remove_others hw hd g hg 0 (hn 0) (hp 0) i hi

end
end FQHEResearch.JainA10Separation
