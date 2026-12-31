import FQHEResearch.StaticD04ChartExactJointEnergy
import FQHEResearch.StaticD04ChartJointComplexTensorSpan

/-! Fixed product constraint in normalized joint chart coordinates:
only the low×low block is prescribed, every other complex amplitude
is freely allowed. Representative double readout detects exact
constraint without imposing a product lift. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

def doubleRead (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (F : Wave s)
    (u : Word (a+1)) (v : Word (b+1)) : ℂ :=
  coeff (clusterExponent r (powersOf u) (powersOf v))
    (F (clusterPattern r (profile u) (profile v)))

theorem double_read_tensor (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s)
    (F : Wave (a+1)) (G : Wave (b+1)) (u : Word (a+1)) (v : Word (b+1)) :
    doubleRead r (clusterTensorLift r F G) u v=StaticD03.Chart.read F u*StaticD03.Chart.read G v := by
  unfold doubleRead StaticD03.Chart.read
  rw [← cluster_right_slice_coeff r (powersOf v)]
  rw [show clusterRightSlice r (powersOf v)
      (clusterTensorLift r F G (clusterPattern r (profile u) (profile v))) =
      clusterSliceWave r (powersOf v) (profile v) (clusterTensorLift r F G) (profile u) from rfl]
  rw [cluster_tensor_slice_wave,Pi.smul_apply,coeff_smul,smul_eq_mul,mul_comm]

theorem normalized_complex_rep_read {u : ι → Word (a+1)} (hu : Separated l u)
    (x : ι → ℂ) (i : ι) :
    StaticD03.Chart.read (normalizedComplexGuiding (l+1) u x) (u i) =
      localNormFactor (a+1)*(repetitions (u i):ℂ)*x i := by
  rw [normalized_complex_repr,complex_signed_rep_read hu]
  ring

theorem normalized_basis_rep_read {u : ι → Word (a+1)} (hu : Separated l u)
    (i j : ι) :
    StaticD03.Chart.read (normalizedBasis (l+1) u j) (u i) =
      if i=j then localNormFactor (a+1)*(repetitions (u i):ℂ) else 0 := by
  have he : normalizedBasis (l+1) u j=
      normalizedComplexGuiding (l+1) u (fun k=>if k=j then 1 else 0) := by
    unfold normalizedBasis normalizedComplexGuiding normalizedGuiding
    congr 1
    funext w
    simp [complexSignedGuiding,guidingSigned,guidingSuperpose,Fintype.sum_prod_type,
      assign,signed]
  rw [he,normalized_complex_rep_read hu]
  split_ifs <;> simp

theorem double_read_joint {u : ι → Word (a+1)} {v : κ → Word (b+1)}
    (hu : Separated l u) (hv : Separated l v)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℂ) (i : ι) (j : κ) :
    doubleRead r (normalizedJointChart r (l+1) u v z) (u i) (v j) =
      localNormFactor (a+1)*(repetitions (u i):ℂ)*
      localNormFactor (b+1)*(repetitions (v j):ℂ)*z i j := by
  unfold normalizedJointChart
  have he : doubleRead r (∑ q,clusterTensorLift r
      (normalizedComplexGuiding (l+1) u (fun i=>z i q)) (normalizedBasis (l+1) v q)) (u i) (v j) =
      ∑ q,doubleRead r (clusterTensorLift r
      (normalizedComplexGuiding (l+1) u (fun i=>z i q)) (normalizedBasis (l+1) v q)) (u i) (v j) := by
    simp [doubleRead,Finset.sum_apply,coeff_sum]
  rw [he]
  simp only [double_read_tensor,normalized_complex_rep_read hu,normalized_basis_rep_read hv]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp
    ring
  · intro q _ hq; simp [Ne.symm hq]

def jointBare {f : P (a+1)} {g : P (b+1)} (A : Sector l d f ι)
    (B : Sector l e g κ) (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) : P s :=
  rename (clusterLeft r) (localNormFactor (a+1) • f) *
    rename (clusterRight r) (localNormFactor (b+1) • g)

theorem joint_fixed_low_necessary {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℂ)
    (H : normalizedJointChart r (l+1) A.words B.words z (fun _=>false)=jointBare A B r) :
    z∈StaticD04.ChartBinding.bothComplex A.localBlock.low B.localBlock.low A.input B.input := by
  intro i hi j hj
  have hP : profile (A.words i)=(fun _=>false) := funext hi
  have hQ : profile (B.words j)=(fun _=>false) := funext hj
  have hd := double_read_joint A.basis.separated B.basis.separated r z i j
  have hB : doubleRead r (normalizedJointChart r (l+1) A.words B.words z) (A.words i) (B.words j) =
      doubleRead r (clusterTensorLift r (lowest (localNormFactor (a+1) • f))
        (lowest (localNormFactor (b+1) • g))) (A.words i) (B.words j) := by
    unfold doubleRead
    rw [hP,hQ,clusterPattern_false,H]
    simp [jointBare,clusterTensorLift,lowest,Function.comp_def]
  rw [hB,double_read_tensor] at hd
  have hA' : StaticD03.Chart.read (lowest (localNormFactor (a+1) • f)) (A.words i) =
      localNormFactor (a+1)*(repetitions (A.words i):ℂ)*(A.input i:ℂ) := by
    have hG := complex_signed_rep_read A.basis.separated (fun k=>(A.input k:ℂ)) i
    unfold StaticD03.Chart.read at hG ⊢
    rw [hP,complex_signed_fixed_low_converse A _ (fun _ _=>rfl)] at hG
    simp [hP,lowest,coeff_smul,hG]
    ring
  -- same readout for B.
  have hB' : StaticD03.Chart.read (lowest (localNormFactor (b+1) • g)) (B.words j) =
      localNormFactor (b+1)*(repetitions (B.words j):ℂ)*(B.input j:ℂ) := by
    have hG := complex_signed_rep_read B.basis.separated (fun k=>(B.input k:ℂ)) j
    unfold StaticD03.Chart.read at hG ⊢
    rw [hQ,complex_signed_fixed_low_converse B _ (fun _ _=>rfl)] at hG
    simp [hQ,lowest,coeff_smul,hG]
    ring
  rw [hA',hB'] at hd
  have hni : (repetitions (A.words i):ℂ)≠0 := Nat.cast_ne_zero.mpr (repetitions_pos _).ne'
  have hnj : (repetitions (B.words j):ℂ)≠0 := Nat.cast_ne_zero.mpr (repetitions_pos _).ne'
  let K : ℂ := localNormFactor (a+1)*(repetitions (A.words i):ℂ)*
    localNormFactor (b+1)*(repetitions (B.words j):ℂ)
  have hK : K≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (local_norm_factor_ne (a+1)) hni) (local_norm_factor_ne (b+1))) hnj
  apply mul_left_cancel₀ hK
  push_cast
  calc
    K*z i j = localNormFactor (a+1)*(repetitions (A.words i):ℂ)*(A.input i:ℂ)*
        (localNormFactor (b+1)*(repetitions (B.words j):ℂ)*(B.input j:ℂ)) := hd.symm
    _ = _ := by unfold K; ring

end
end FQHEResearch.StaticD05.ChartBinding
