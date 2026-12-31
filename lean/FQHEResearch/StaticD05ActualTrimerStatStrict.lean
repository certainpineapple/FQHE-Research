import FQHEResearch.StaticD05TopLayerPairZero
import FQHEResearch.StaticD05PairOrientationCovariance
import FQHEResearch.StaticD05Three

/-! Strictness of the actual labelled three-particle physical
contact at the local minimal degree after genuine exchange
projection. The proof descends all four cyclotron bar counts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

private theorem bars_le_three_local (b : Pattern 3) : bars b≤3 := by
  simp only [bars,Fin.sum_univ_three]
  split_ifs <;> omega

private theorem actual_trimer_edges_zero {p : ℕ} (hp : p=1 ∨ p=2)
    {F : Wave 3} (hz : (∑ k,tripleEdge p k F)=0) :
    ∀ i j : Fin 3,i≠j → contact i j p F=0 := by
  have hE : ∀ k : Fin 3,tripleEdge p k F=0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _=>contact_nonneg (edge k).1 (edge k).2 F)).mp hz k (Finset.mem_univ _)
  have h01 : contact 0 1 p F=0 := hE 0
  have h02 : contact 0 2 p F=0 := hE 1
  have h12 : contact 1 2 p F=0 := hE 2
  have h10 : contact 1 0 p F=0 :=
    (swap_actual_contact hp (by decide : (0:Fin 3)≠1) F).trans h01
  have h20 : contact 2 0 p F=0 :=
    (swap_actual_contact hp (by decide : (0:Fin 3)≠2) F).trans h02
  have h21 : contact 2 1 p F=0 :=
    (swap_actual_contact hp (by decide : (1:Fin 3)≠2) F).trans h12
  have cases3 : ∀ i j : Fin 3,i≠j →
      (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=2) ∨
      (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) := by decide
  intro i j hne
  rcases cases3 i j hne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h01
  · exact h02
  · exact h12
  · exact h10
  · exact h20
  · exact h21

theorem actual_trimer_kernel_zero {p : ℕ} (hp : p=1 ∨ p=2)
    {F : Wave 3} (hs : Statistics (p-1) F) (hd : Degree (3*(p-1)) F)
    (hz : (∑ k,tripleEdge p k F)=0) : F=0 := by
  have hC := actual_trimer_edges_zero hp hz
  have step (m : ℕ) (hhigh : ∀ b : Pattern 3,m<bars b → F b=0) :
      ∀ b : Pattern 3,bars b=m → F b=0 := by
    have hZ : Zero (p-1) (exactBarLayer m F) :=
      fun i j hne=>top_layer_pair_zero hp hne hs (hC i j hne) hhigh
    have H := trimer_zero (exact_bar_layer_statistics m hs)
      (exact_bar_layer_degree _ m hd) hZ
    intro b hb
    simpa [exactBarLayer,hb] using congrFun H b
  have h3 := step 3 (fun b hb=>False.elim (not_lt_of_ge (bars_le_three_local b) hb))
  have h2 := step 2 (fun b hb=>h3 b (by have := bars_le_three_local b; omega))
  have h1 := step 1 (fun b hb=>by
    have h : bars b=2 ∨ bars b=3 := by have := bars_le_three_local b; omega
    rcases h with h|h
    · exact h2 b h
    · exact h3 b h)
  have h0 := step 0 (fun b hb=>by
    have h : bars b=1 ∨ bars b=2 ∨ bars b=3 := by have := bars_le_three_local b; omega
    rcases h with h|h|h
    · exact h1 b h
    · exact h2 b h
    · exact h3 b h)
  funext b
  have h : bars b=0 ∨ bars b=1 ∨ bars b=2 ∨ bars b=3 := by
    have := bars_le_three_local b
    omega
  rcases h with h|h|h|h
  · exact h0 b h
  · exact h1 b h
  · exact h2 b h
  · exact h3 b h

theorem actual_trimer_stat_strict {p : ℕ} (hp : p=1 ∨ p=2)
    {F : Wave 3} (hs : Statistics (p-1) F) (hd : Degree (3*(p-1)) F)
    (hF : F≠0) : 0<∑ k,tripleEdge p k F := by
  apply lt_of_le_of_ne (Finset.sum_nonneg fun k _=>contact_nonneg (edge k).1 (edge k).2 F)
  intro h
  exact hF (actual_trimer_kernel_zero hp hs hd h.symm)

end
end FQHEResearch.StaticD05
