import FQHEResearch.JainK01Allowed
import FQHEResearch.JainK01Restriction
import FQHEResearch.JainK01Shell
import FQHEResearch.JainA06Exchange

/-! Paper II, Appendix A1. Every unrotated spectator coefficient
is in the local determinant span. No flux truncation on that span. -/

open MvPolynomial
namespace FQHEResearch.JainK01Local
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Alternant JainK01Grade JainK01Projection
open JainK01Restriction JainK01Allowed JainK01Shell JainK01Sphere
open JainA02PhysicalDelta JainA02RelativeIdeal JainA08Orbit

variable {N n k p : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

theorem alt_tensor_mem (hp : 1 ≤ p) (R : Index N → Row) (hr : ∀ i, R i ∈ rows) :
    alt N p (applyRows R (Delta N ^ p)) ∈ full N p := by
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hr i)
  let T := (alt N p).compMultilinearMap (tensor (Delta N ^ p))
  have he : (fun i => ∑ a ∈ (c i).support, c i a • ordinary a) = R := funext hc
  change T R ∈ full N p
  rw [← he,T.map_sum_finset (α:=fun _ => Label) (fun i a => c i a • ordinary a)
    (fun i => (c i).support)]
  apply Submodule.sum_mem
  intro a _
  rw [T.map_smul_univ (fun i => c i (a i)) (fun i => ordinary (a i))]
  apply Submodule.smul_mem
  change alt N p (applyRows (ordinary ∘ a) (Delta N ^ p)) ∈ full N p
  rw [← slater_alt hp]
  exact Submodule.subset_span ⟨a,rfl⟩

theorem alt_restrict_mem (hp : 1 ≤ p) (R : Index N → Row) (hr : ∀ i, R i ∈ rows)
    (v : J → ℕ) (f : P N) (hf : rename (JainA06.inside e) (Delta k ^ p) ∣ f) :
    alt k p (extract e v (applyRows R f)) ∈ full k p := by
  obtain ⟨g,rfl⟩ := hf
  induction g using MvPolynomial.induction_on' with
  | add _ _ h g => rw [mul_add,map_add,map_add,map_add]; exact Submodule.add_mem _ h g
  | monomial d c =>
    rw [tensor_restrict,map_smul]
    exact Submodule.smul_mem _ _ (alt_tensor_mem hp _ (fun i => shift_mem _ (hr _)))

theorem symm_restrict (hp : 1 ≤ p) (R : Index N → Row) (hr : ∀ i, R i ∈ rows)
    (v : J → ℕ) :
    extract e v (slater R (Delta N ^ p)) ∈ full k p := by
  have hs : Symmetry p (extract e v (slater R (Delta N ^ p))) := by
    rw [slater_alt hp]
    intro σ x
    have h := alt_symmetry (applyRows R (Delta N ^ p)) p
      (JainA06.liftPerm e σ) (join e x v)
    have he : join e x v ∘ JainA06.liftPerm e σ = join e (x ∘ σ) v := by
      funext i
      cases hi : e i <;> simp [join,JainA06.liftPerm,hi]
    rw [he,character,JainA06.liftPerm_sign] at h
    exact h
  have ha : alt k p (extract e v (slater R (Delta N ^ p))) ∈ full k p := by
    rw [slater,map_sum,map_sum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul,map_smul]
    exact Submodule.smul_mem _ _ (alt_restrict_mem e hp _ (fun i => hr (σ i)) v _
      (internal_factor e p))
  rw [alt_fixed hs] at ha
  exact (Submodule.smul_mem_iff _ (by exact_mod_cast Fintype.card_ne_zero)).mp ha

theorem wave_restrict (s : Shell N n) (hn : 3 ≤ n) (hp : 1 ≤ p) (v : J → ℕ) :
    extract e v (coordinates N (wave s p).val) ∈ full k p := by
  have hm := symm_restrict e hp (shellRow (flux n p) ∘ s)
    (fun i => shellRow_mem _ _) v
  rw [← physical_projected s hn p,map_smul] at hm
  exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (scale_ne _))).mp hm

end FQHEResearch.JainK01Local
