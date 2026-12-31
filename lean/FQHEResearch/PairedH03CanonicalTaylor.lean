import FQHEResearch.PairedH03Probe
import FQHEResearch.ChargedB07GridOrder

/-! Literal canonical two-pair collapse and the degree-18 Taylor row.
Coefficients of the three channels can be chosen on the common
diagonal, i.e. as polynomials of the center and spectators only. -/

namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02RelativeOrderExact
open JainA02CenteredCoordinates JainA02DeltaRelativeMinimum
open JainA02TargetClusterOrder JainA05LocalOrders
noncomputable section
variable {N : ℕ}

def canonicalPairs (r : Sites N) (i : Fin (N+1)) :=
  if i = r 1 then r 0 else if i = r 3 then r 2 else i

theorem canonicalPairs_spec (r : Sites N) : TwoPairs r (canonicalPairs r) := by
  constructor <;> simp [canonicalPairs,r.injective.eq_iff]

theorem canonical_contact_iff (t : ℂ) (Q : P N) :
    Contact t Q ↔ ∀ r : Sites N, rename (canonicalPairs r) Q ∈ probe r t := by
  constructor
  · intro h r
    exact h r _ (canonicalPairs_spec r)
  · intro h r ρ hρ
    obtain ⟨a,b,c,hrow,hrem⟩ := h r
    have hcomp : ρ ∘ canonicalPairs r = ρ := by
      funext i
      by_cases h₁ : i = r 1
      · subst i
        simp [canonicalPairs,hρ.w₀,hρ.w₁]
      by_cases h₂ : i = r 3
      · subst i
        simp [canonicalPairs,h₁,hρ.v₀,hρ.v₁]
      simp [canonicalPairs,h₁,h₂]
    have hjet : rename ρ (jet r a b c) =
        jet r (rename ρ a) (rename ρ b) (rename ρ c) := by
      simp [jet,channelA,channelB,channelC,common,hρ.w₀,hρ.v₀,hρ.x,hρ.y]
    have hr := relative_rename ρ hρ.maps hrem
    rw [hρ.w₀,map_sub,rename_rename,hcomp,hjet] at hr
    refine ⟨rename ρ a,rename ρ b,rename ρ c,?_,hr⟩
    simpa only [row,map_add,map_mul,rename_C,map_zero] using
      congrArg (rename ρ) hrow

def diagonal (r : Sites N) (Q : P N) : P N :=
  rename (collapseCluster (cluster r) (r 0)) Q

theorem diagonal_idem (r : Sites N) (Q : P N) :
    diagonal r (diagonal r Q) = diagonal r Q := by
  have hc : collapseCluster (cluster r) (r 0) ∘ collapseCluster (cluster r) (r 0) =
      collapseCluster (cluster r) (r 0) := by
    funext i
    by_cases h : i ∈ cluster r
    · simp [collapseCluster,h,site_mem]
    · simp [collapseCluster,h]
  simp only [diagonal,rename_rename,hc]

theorem diagonal_remainder (r : Sites N) (Q : P N) :
    Q-diagonal r Q ∈ J r 1 := by
  apply FQHEResearch.TwoHoles.Grid.order_one
  change diagonal r (Q-diagonal r Q) = 0
  rw [show diagonal r (Q-diagonal r Q) = diagonal r Q-diagonal r (diagonal r Q) by
    simp only [diagonal,map_sub],diagonal_idem,sub_self]

private theorem relPow (r : Sites N) {F : P N} (h : F ∈ J r 1) (n : ℕ) :
    F^n ∈ J r n := by
  induction n with
  | zero =>
    rw [J,relative_order_iff]
    exact order_any _ _
  | succ n ih =>
    rw [pow_succ]
    exact relative_mul _ _ n 1 _ _ ih h

private theorem mulJ (r : Sites N) {a b : ℕ} {F G : P N}
    (hF : F ∈ J r a) (hG : G ∈ J r b) : F*G ∈ J r (a+b) :=
  relative_mul _ _ _ _ _ _ hF hG

set_option maxHeartbeats 1000000 in
theorem channels_order (r : Sites N) :
    let w : P N := X (r 0)
    let v : P N := X (r 2)
    let x : P N := X (r 4)
    let y : P N := X (r 5)
    channelA w v x y ∈ J r 18 ∧ channelB w v x y ∈ J r 18 ∧
      channelC w v x y ∈ J r 18 := by
  dsimp only
  let w : P N := X (r 0)
  let v : P N := X (r 2)
  let x : P N := X (r 4)
  let y : P N := X (r 5)
  change channelA w v x y ∈ J r 18 ∧ channelB w v x y ∈ J r 18 ∧
    channelC w v x y ∈ J r 18
  have gap (i j : Fin 6) : (X (r i) - X (r j) : P N) ∈ J r 1 :=
    Graph.gap_mem (site_mem r i) (site_mem r j)
  have hwv : w-v ∈ J r 1 := gap 0 2
  have hxw : x-w ∈ J r 1 := gap 4 0
  have hxv : x-v ∈ J r 1 := gap 4 2
  have hyw : y-w ∈ J r 1 := gap 5 0
  have hyv : y-v ∈ J r 1 := gap 5 2
  have hxy : x-y ∈ J r 1 := gap 4 5
  have hyx : y-x ∈ J r 1 := gap 5 4
  have hhalf : (C (1/2:ℂ) : P N)+C (1/2:ℂ) = 1 := by
    rw [← map_add]
    norm_num
  have hx : x-C (1/2)*(w+v) ∈ J r 1 := by
    rw [show x-C (1/2)*(w+v) = C (1/2)*(x-w)+C (1/2)*(x-v) by
      linear_combination -x*hhalf]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxw) (Ideal.mul_mem_left _ _ hxv)
  have hy : y-C (1/2)*(w+v) ∈ J r 1 := by
    rw [show y-C (1/2)*(w+v) = C (1/2)*(y-w)+C (1/2)*(y-v) by
      linear_combination -y*hhalf]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hyw) (Ideal.mul_mem_left _ _ hyv)
  have h8 : (x-w)^2*(x-v)^2*(y-w)^2*(y-v)^2 ∈ J r 8 :=
    mulJ r (a:=6) (b:=2) (mulJ r (a:=4) (b:=2) (mulJ r (a:=2) (b:=2) (relPow r hxw 2) (relPow r hxv 2))
      (relPow r hyw 2)) (relPow r hyv 2)
  have hc : common w v x y ∈ J r 14 := mulJ r (a:=6) (b:=8) (relPow r hwv 6) h8
  refine ⟨?_,?_,?_⟩
  · unfold channelA
    exact mulJ r (a:=8) (b:=10) (relPow r hwv 8) (mulJ r (a:=8) (b:=2) h8 (relPow r hyx 2))
  · unfold channelB
    exact mulJ r (a:=17) (b:=1) (mulJ r (a:=16) (b:=1) (mulJ r (a:=14) (b:=2) hc (relPow r hxy 2)) hx) hy
  · unfold channelC
    exact mulJ r (a:=14) (b:=4) hc (mulJ r (a:=3) (b:=1) (mulJ r (a:=2) (b:=1) (mulJ r (a:=1) (b:=1) hxw hxv) hyw) hyv)

set_option maxHeartbeats 1000000 in
theorem jet_diagonal_remainder (r : Sites N) (a b c : P N) :
    jet r a b c - jet r (diagonal r a) (diagonal r b) (diagonal r c) ∈ J r 19 := by
  obtain ⟨ha,hb,hc⟩ := channels_order r
  rw [show jet r a b c - jet r (diagonal r a) (diagonal r b) (diagonal r c) =
    channelA (X (r 0)) (X (r 2)) (X (r 4)) (X (r 5))*(a-diagonal r a) +
    channelB (X (r 0)) (X (r 2)) (X (r 4)) (X (r 5))*(b-diagonal r b) +
    channelC (X (r 0)) (X (r 2)) (X (r 4)) (X (r 5))*(c-diagonal r c) by
    simp only [jet, add_sub_add_comm, ← mul_sub]]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (mulJ r (a:=18) (b:=1) ha (diagonal_remainder r a)) (mulJ r (a:=18) (b:=1) hb (diagonal_remainder r b)))
    (mulJ r (a:=18) (b:=1) hc (diagonal_remainder r c))

/-- All-center degree-18 row after canonical collapse, with actual
coefficients independent of relative offsets and exact order-19 remainder. -/
def TaylorContact (t : ℂ) (Q : P N) : Prop :=
  ∀ r : Sites N, ∃ a b c : P N,
    diagonal r a = a ∧ diagonal r b = b ∧ diagonal r c = c ∧
    row t a b c = 0 ∧ orderAtLeast ((cluster r).erase (r 0)) 19
      (centerMap (cluster r) (r 0) (rename (canonicalPairs r) Q - jet r a b c))

theorem contact_taylor_iff (t : ℂ) (Q : P N) :
    Contact t Q ↔ TaylorContact t Q := by
  rw [canonical_contact_iff]
  constructor
  · intro h r
    obtain ⟨a,b,c,hr,hrem⟩ := h r
    refine ⟨diagonal r a,diagonal r b,diagonal r c,
      diagonal_idem _ _,diagonal_idem _ _,diagonal_idem _ _,?_,?_⟩
    · simpa only [diagonal,row,map_add,map_mul,rename_C,map_zero] using
        congrArg (diagonal r) hr
    · apply (relative_order_iff _ _ _).mp
      have ht := Ideal.add_mem (J r 19) hrem (jet_diagonal_remainder r a b c)
      convert ht using 1 <;> ring
  · intro h r
    obtain ⟨a,b,c,_,_,_,hr,hrem⟩ := h r
    exact ⟨a,b,c,hr,(relative_order_iff _ _ _).mpr hrem⟩

end
end FQHEResearch.PairedH03
