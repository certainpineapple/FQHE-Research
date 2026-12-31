import FQHEResearch.JainK01Edge
import FQHEResearch.JainK01Factor

/-! Appendix A2. The sum of three least costs is attained exactly
at the boundary between two filled displacement blocks. -/

open Equiv
namespace FQHEResearch.JainK01Saturation
open FQHEResearch
open JainK01Rows JainK01Expansion JainK01Edge JainK01Blocks JainK01Factor

variable {m n t M : ℕ}

def disp (l : Label) : ℤ := (l.1 : ℤ) - l.2.val

theorem matching {l : Fin t → Label} {a x : Fin t → ℕ} {p : Args t}
    (h : term (proj M ∘ l) a a x p ≠ 0) (i : Fin t) :
    (x i : ℤ) = disp (l (p.1 i)) + (a (p.2.1 i) : ℤ) + (a (p.2.2 i) : ℤ) := by
  have hr : proj M (l (p.1 i)) (a (p.2.1 i) + a (p.2.2 i)) (x i) ≠ 0 := by
    intro he
    apply h
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i) he]
    simp
  simp only [proj,shift,projected,LinearMap.coe_mk,AddHom.coe_mk] at hr
  unfold disp
  split at hr <;> first | omega | contradiction

theorem total_degree {l : Fin t → Label} {a x : Fin t → ℕ}
    (h : triple (proj M ∘ l) a a x ≠ 0) :
    ∑ i, (x i : ℤ) = (∑ i, disp (l i)) + (∑ i, (a i : ℤ)) + ∑ i, (a i : ℤ) := by
  rw [sum_term] at h
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  simp only [matching hp,Finset.sum_add_distrib]
  rw [Equiv.sum_comp p.1 (fun i => disp (l i)),
    Equiv.sum_comp p.2.1 (fun i => (a i : ℤ)),Equiv.sum_comp p.2.2 (fun i => (a i : ℤ))]

theorem saturated (e : Split m n t) {l : Fin t → Label} {a x : Fin t → ℕ} {d b : ℤ}
    (hl : Gap e (disp ∘ l) d) (ha : Gap e (fun i => (a i : ℤ)) b)
    (h : triple (proj M ∘ l ∘ left e) (a ∘ left e) (a ∘ left e) (x ∘ left e) ≠ 0)
    (p : Args t) (hp : term (proj M ∘ l) a a x p ≠ 0) :
    p ∈ Set.range (weld e) := by
  have he := total_degree h
  have hf := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin m)) = Finset.univ)
    (fun i _ => matching hp (left e i))
  obtain ⟨h₁,g₁⟩ := minimum e hl p.1
  obtain ⟨h₂,g₂⟩ := minimum e ha p.2.1
  obtain ⟨h₃,g₃⟩ := minimum e ha p.2.2
  simp only [Function.comp_apply,Finset.sum_add_distrib] at he hf h₁ g₁
  obtain ⟨⟨σ,τ⟩,hσ⟩ := g₁ (by omega)
  obtain ⟨⟨π,α⟩,hπ⟩ := g₂ (by omega)
  obtain ⟨⟨ρ,β⟩,hρ⟩ := g₃ (by omega)
  exact ⟨((σ,π,ρ),(τ,α,β)),Prod.ext hσ (Prod.ext hπ hρ)⟩

end FQHEResearch.JainK01Saturation
