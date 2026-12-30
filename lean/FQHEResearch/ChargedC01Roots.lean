import FQHEResearch.ChargedC01Clearing
import FQHEResearch.JainA05Alternant

/-! Extraction after antisymmetrization. Any denominator root missing
at the first electron must come from the corresponding marked row. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05LocalRows JainA05Alternant

variable {q r p : ℕ} {m : Marks q r} {S : Finset ℂ} {t : Args r} {z : ℂ}

def Distinct (m : Marks q r) : Prop :=
  ∀ i a b, m a = some i → m b = some i → a = b

theorem prefactor_zero (hz : z ∈ omitPoint S t (m 0)) {x : Fin (q+1) → ℂ}
    (hx : x 0 = z) : eval x (prefactor S t m) = 0 := by
  rw [prefactor,map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ 0)
  rw [chargedB02Lift_eval,hx]
  exact chargedCenterProduct_eval_eq_zero _ _ hz

theorem root_term (p : ℕ) (hz : z ∈ S) (hm : Distinct m) (d : Fin (q+1) → Row)
    (x : Fin (q+1) → ℂ) (hx : x 0 = z) :
    jet r (fun u => eval x (prefactor S t m * core p t m d u)) = 0 := by
  classical
  by_cases h : z ∈ omitPoint S t (m 0)
  · simp only [map_mul,prefactor_zero h hx,zero_mul]
    exact map_zero _
  cases he : m 0 with
  | none => rw [he] at h; exact absurd hz h
  | some i =>
    rw [he,omitPoint,Finset.mem_erase] at h
    have hi : z = t i := by by_contra hn; exact h ⟨hn,hz⟩
    rw [hi] at hx
    have hu (b : Fin q) : m b.succ ≠ some i := fun hb => b.succ_ne_zero (hm i _ _ hb he)
    have hc := core_invisible (t:=t) p he hu d _ (free_const (eval x (prefactor S t m)))
      (point x) (fun _ hv => hv x hx)
    simp only [map_mul]
    exact hc

theorem state_root (hz : z ∈ S) (hm : Distinct m) (d : Fin (q+1) → Row)
    {f : P q} (hf : Extracts (jet r) (state p S t m d) f) :
    f ∈ root q z := by
  intro x hx
  change point x f = 0
  rw [hf (point x)]
  let a := fun (σ : Equiv.Perm (Fin (q+1))) (u : Args r) =>
    eval x (prefactor S t (m ∘ σ) * core p t (m ∘ σ) (d ∘ σ) u)
  have he : (fun u => point x (state p S t m d u)) =
      ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • a σ := by
    funext u
    simp only [state_sum,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    rfl
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro σ _
  have hs : Distinct (m ∘ σ) := fun i _ _ ha hb => σ.injective (hm i _ _ ha hb)
  rw [map_smul,show jet r (a σ) = 0 from root_term p hz hs (d ∘ σ) x hx,smul_zero]

theorem state_all_roots (hp : 1 ≤ p) (hz : z ∈ S) (hm : Distinct m)
    (d : Fin (q+1) → Row) {f : P q} (hf : Extracts (jet r) (state p S t m d) f)
    (j : Fin (q+1)) : X j - C z ∣ f := by
  have hu : f ∈ U q p := hf.mem fun u => Submodule.smul_mem _ _ (localDet_mem _ _)
  have h := state_root hz hm d hf
  apply root_dvd
  intro x hx
  let σ := Equiv.swap (0 : Fin (q+1)) j
  have he : eval x (rename σ f) = 0 := by
    rw [eval_rename]
    exact h _ (by simp [σ,hx])
  rw [U_statistics hp hu σ,map_mul,map_pow,map_intCast] at he
  apply (mul_eq_zero.mp he).resolve_left
  apply pow_ne_zero
  exact_mod_cast (Equiv.Perm.sign σ).ne_zero

end FQHEResearch.ChargedC01
