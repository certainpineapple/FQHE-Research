import FQHEResearch.JainA08GraphRootSign

/-! Graph automorphisms may preserve the two rows or exchange them.
Both row sums give the same parity for the canonical root powers. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

variable {h r m : ℕ}

def rowB : Vertex h r → Bool := Sum.elim (fun _ => false) (fun _ => true)
noncomputable def edge (u v : Vertex h r) := wt u v + wt v u

structure IsMove (τ : Equiv.Perm (Vertex h r)) : Prop where
  edges : ∀ u v, edge (τ u) (τ v) = edge u v
  rows : ∃ b : Bool, ∀ u, rowB (τ u) = (rowB u ^^ b)

variable {τ σ : Equiv.Perm (Vertex h r)}

theorem IsMove.trans (ht : IsMove τ) (hs : IsMove σ) : IsMove (τ.trans σ) := by
  obtain ⟨a,ha⟩ := ht.rows
  obtain ⟨b,hb⟩ := hs.rows
  refine ⟨fun u v => (hs.edges _ _).trans (ht.edges u v), a ^^ b, fun u => ?_⟩
  simp only [Equiv.trans_apply,hb,ha,Bool.xor_assoc]

theorem IsMove.incoming_eq (ht : IsMove τ) {q g : Vertex h r → Fin m}
    (he : ∀ v, q (τ v) = g v) (u : Vertex h r) : incoming q (τ u) = incoming g u := by
  rw [incoming, ← Equiv.sum_comp τ]
  change (∑ v, if q (τ v) < q (τ u) then edge (τ u) (τ v) else 0) = _
  simp only [he,ht.edges]
  rfl

theorem IsMove.raw_initial (ht : IsMove τ) {q g : Vertex h r → Fin m}
    (he : ∀ v, q (τ v) = g v) (hz : ∀ u v, g u = g v → wt u v = 0) :
    ∃ b : Bool, coeff (Finsupp.mapDomain g (inflow g))
      (raw (fun v => X (q v)) : MvPolynomial (Fin m) ℂ) =
      (-1:ℂ)^(∑ v, if rowB v = b then incoming g v else 0) := by
  have hq (u v : Vertex h r) (huv : q u = q v) : wt u v = 0 := by
    obtain ⟨x,rfl⟩ := τ.surjective u
    obtain ⟨y,rfl⟩ := τ.surjective v
    rw [he,he] at huv
    have H := ht.edges x y
    rw [edge,edge,hz x y huv,hz y x huv.symm] at H
    omega
  have hf : Finsupp.mapDomain g (inflow g) = Finsupp.mapDomain q (inflow q) := by
    ext i
    rw [map_at,map_at,← Equiv.sum_comp τ (fun u => if q u = i then inflow q u else 0)]
    apply Finset.sum_congr rfl
    intro u _
    rw [he]
    change _ = if g u = i then incoming q (τ u) else 0
    rw [ht.incoming_eq he]
    rfl
  obtain ⟨b,hb⟩ := ht.rows
  refine ⟨!b, ?_⟩
  rw [hf,JainA08Graph.raw_initial q hq,incoming_sign]
  have hs : (∑ a, incoming q (.inr a)) =
      (∑ v, if rowB v = true then incoming q v else 0) := by
    conv_rhs => rw [Fintype.sum_sum_type]
    simp only [rowB,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,if_true,
      Finset.sum_const_zero,zero_add]
  rw [hs,← Equiv.sum_comp τ]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [hb, ht.incoming_eq he]
  cases b <;> cases rowB v <;> rfl

private theorem positive_count (r : ℕ) :
    (∑ a : Row 1 r, incoming site (.inl a)) =
      r.choose 2 + 2 * (5+5*r + r.choose 2) := by
  simp only [site_incoming,Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
    occupation,Finset.sum_add_distrib,← Finset.mul_sum]
  have he : ∑ j : Fin r, j.val = r.choose 2 := by
    simpa only [Finset.sum_range_id, Nat.choose_two_right, id] using Fin.sum_univ_eq_sum_range (fun j => j) r
  simp [he]
  omega

theorem canonical_move {τ : Equiv.Perm (Vertex 1 r)} (ht : IsMove τ)
    (b : Slot 1 r → Bool) :
    coeff (packed r) (identified ((flips b).trans τ)) = (-1:ℂ)^r.choose 2 := by
  let q := site ∘ ((flips b).trans τ).symm
  have he (v : Vertex 1 r) : q (τ v) = site v := by
    simp only [q,Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply]
    exact flip_site b v
  obtain ⟨c,hc⟩ := ht.raw_initial he site_zero
  have h : inflow (@site r) = Finsupp.equivFunOnFinite.symm occupation := by
    ext v
    exact site_incoming v
  rw [h] at hc
  refine hc.trans ?_
  rw [Fintype.sum_sum_type]
  cases c <;> simp only [rowB,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,Bool.true_eq_false,
    if_false,if_true,Finset.sum_const_zero,zero_add,add_zero,negative_count,positive_count,
    pow_add,pow_mul,neg_one_sq,one_pow,mul_one]

end FQHEResearch.JainA08Graph
