import FQHEResearch.StaticD05Bounds
import FQHEResearch.StaticD05Slice
import FQHEResearch.StaticD05Faithful

/-! Simultaneous realization of all high-mode projections (D.32).
The resulting preimage lies in the sum of their images. -/

namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
open StaticD03.Plane MvPolynomial
noncomputable section

variable {I : Type} [Fintype I] {T : I → Fin 7} {d D : ℕ}

def packet (T : I → Fin 7) (d D : ℕ) : Submodule ℂ (I → P 4) where
  carrier := {v | ∀ i, Relative 4 d (v i) ∧ slice (T i) d D (v i) = v i}
  zero_mem' := fun _ => ⟨.zero _,map_zero _⟩
  add_mem' := by
    intro v w hv hw i
    exact ⟨(hv i).1.add (hw i).1,by rw [Pi.add_apply,map_add,(hv i).2,(hw i).2]⟩
  smul_mem' := by
    intro c v hv i
    exact ⟨by rw [Pi.smul_apply,← C_mul']; exact (hv i).1.scale c,
      by rw [Pi.smul_apply,map_smul,(hv i).2]⟩

instance (T : I → Fin 7) (d D : ℕ) : FiniteDimensional ℂ (packet T d D) := by
  let L : packet T d D →ₗ[ℂ] (I → ArraySpace d) :=
    LinearMap.pi fun i => (tensor d).comp ((LinearMap.proj i).comp (packet T d D).subtype)
  apply FiniteDimensional.of_injective L
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  exact Subtype.ext (funext fun i => tensor_faithful (v.prop i).1 (congrFun hv i))

theorem rel_sum {f : I → P 4} (h : ∀ i, Relative 4 d (f i)) : Relative 4 d (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

def gramMap (T : I → Fin 7) (d D : ℕ) : Module.End ℂ (packet T d D) where
  toFun v := ⟨fun i => slice (T i) d D (∑ j, v.val j),fun _ => by
    have hr := rel_sum (fun j => (v.prop j).1)
    exact ⟨(slice_relative _ _ hr).1,slice_twice _ _ hr⟩⟩
  map_add' v w := by
    apply Subtype.ext
    funext i
    simp [Finset.sum_add_distrib]
  map_smul' c v := by
    apply Subtype.ext
    funext i
    simp [← Finset.smul_sum]

omit [Fintype I] in
theorem packet_separated (hT : Function.Injective T) (v : packet T d D) :
    Separated (error D d) (fun i => tensor d (v.val i)) := by
  have hb (i) : Band (T i) D (v.val i) := by
    simpa only [(v.prop i).2] using slice_band (T i) D (v.prop i).1
  exact fun i j hij => band_overlap (hT.ne hij) (hb i) (hb j) le_rfl

theorem gram_surjective (hT : Function.Injective T)
    (hs : Fintype.card I * error D d < 1) : Function.Surjective (gramMap T d D) := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v h
  let f := ∑ i, v.val i
  have hf : Relative 4 d f := rel_sum fun i => (v.prop i).1
  have he (i) : ⟪tensor d (v.val i),tensor d f⟫ = 0 := by
    have hz : slice (T i) d D f = 0 := congrFun (congrArg Subtype.val h) i
    have ha := slice_adjoint (T i) D (v.prop i).1 hf
    rwa [(v.prop i).2,hz,map_zero,inner_zero_right] at ha
  have hz : ∑ i, tensor d (v.val i) = 0 := by
    rw [← map_sum]
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    change ⟪tensor d (∑ i, v.val i),tensor d f⟫ = 0
    rw [map_sum,sum_inner]
    exact Finset.sum_eq_zero fun i _ => by simpa only [f,map_sum] using he i
  have hzero := gram_injective (error_nonneg _ _) (packet_separated hT v) hs hz
  exact Subtype.ext (funext fun i => tensor_faithful (v.prop i).1 (hzero i))

end
end FQHEResearch.StaticD05.Four
