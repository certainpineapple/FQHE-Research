import FQHEResearch.StaticD05Expansion
import FQHEResearch.StaticD05Overlap

/-! The high-occupation projection on a single homogeneous component.
The discarded part has internal order at least D+1. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane
noncomputable section

variable {t : Fin 7} {k d : ℕ} {f g : P 4}

theorem Deep.lower (h : Deep t d f) (hk : k ≤ d) : Deep t k f := by
  induction h generalizing k with
  | base => rw [show k = 0 by omega]; exact .base _
  | zero => exact .zero _
  | add _ _ a b => exact (a hk).add (b hk)
  | step he _ ih =>
    cases k with
    | zero => exact .base _
    | succ k => exact .step he (ih (by omega))

def slice (t : Fin 7) (d D : ℕ) : P 4 →ₗ[ℂ] P 4 :=
  ∑ i ∈ Finset.range (D+1), select t d i

theorem slice_mode (D : ℕ) (hk : k ≤ d) (hf : Mode t k f) :
    slice t d D f = if k ≤ D then f else 0 := by
  simp [slice,LinearMap.sum_apply,select_mode _ hk hf,Nat.lt_succ_iff]

theorem slice_relative (t : Fin 7) (D : ℕ) (hf : Relative 4 d f) :
    Relative 4 d (slice t d D f) ∧ Deep t (D+1) (f-slice t d D f) := by
  have he := expand_relative t hf
  clear hf
  induction he with
  | atom hk h hdeep hm =>
    rw [slice_mode D hk hm]
    split_ifs with h'
    · rw [sub_self]; exact ⟨h,.zero _⟩
    · rw [sub_zero]; exact ⟨.zero _,hdeep.lower (by omega)⟩
  | add _ _ a b =>
    rw [map_add,add_sub_add_comm]
    exact ⟨a.1.add b.1,a.2.add b.2⟩

theorem selected_mode (t : Fin 7) (i : ℕ) (hf : Relative 4 d f) :
    Mode t i (select t d i f) := by
  have he := expand_relative t hf
  clear hf
  induction he with
  | atom hk _ _ hm =>
    rw [select_mode i hk hm]
    split_ifs with he
    · rw [he]; exact hm
    · exact .zero _ _
  | add _ _ a b => rw [map_add]; exact a.add b

theorem slice_band (t : Fin 7) (D : ℕ) (hf : Relative 4 d f) :
    Band t D (slice t d D f) :=
  ⟨fun i => select t d i f,fun i _ => selected_mode t i hf,
    by rw [slice,LinearMap.sum_apply]⟩

theorem slice_twice (t : Fin 7) (D : ℕ) (hf : Relative 4 d f) :
    slice t d D (slice t d D f) = slice t d D f := by
  have he := expand_relative t hf
  clear hf
  induction he with
  | atom hk _ _ hm =>
    rw [slice_mode D hk hm]
    split_ifs with h
    · rw [slice_mode D hk hm,if_pos h]
    · exact map_zero _
  | add _ _ a b => rw [map_add,map_add,a,b]

theorem slice_adjoint (t : Fin 7) (D : ℕ) (hf : Relative 4 d f) (hg : Relative 4 d g) :
    @inner ℂ _ _ (tensor d (slice t d D f)) (tensor d g) =
      @inner ℂ _ _ (tensor d f) (tensor d (slice t d D g)) := by
  have he := expand_relative t hf
  clear hf
  induction he with
  | add _ _ a b => rw [map_add,map_add,map_add,inner_add_left,inner_add_left,a,b]
  | @atom k f hk _ _ hm =>
    have he' := expand_relative t hg
    clear hg
    induction he' with
    | add _ _ a b => rw [map_add,map_add,map_add,inner_add_right,inner_add_right,a,b]
    | @atom j g hj _ _ hn =>
      rw [slice_mode D hk hm,slice_mode D hj hn]
      split_ifs <;> simp only [map_zero,inner_zero_left,inner_zero_right] <;>
        first | rfl | exact hm.orthogonal hn (by omega) d | exact (hm.orthogonal hn (by omega) d).symm

end
end FQHEResearch.StaticD05.Four
