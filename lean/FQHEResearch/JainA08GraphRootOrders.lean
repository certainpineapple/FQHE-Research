import FQHEResearch.JainA08GraphRootLeaves

/-! Parameterize the surviving permutations by three binary decisions,
a permutation of regular pairs, and a flip for every merged pair. -/

namespace FQHEResearch.JainA08Graph

variable {r : ℕ}

abbrev Orders (r : ℕ) :=
  Bool × Equiv.Perm (Fin r) × Bool × Bool × (Slot 1 r → Bool)

def orderMap : Orders r → Equiv.Perm (Vertex 1 r)
  | (c,p,a,b,w) => ((flips w).trans (leaves r a b)).trans (arrange c p)

theorem order_slot (c : Bool) (p : Equiv.Perm (Fin r)) (a b : Bool)
    (w : Slot 1 r → Bool) (s : Slot 1 r) :
    slot (orderMap (c,p,a,b,w) (coreA s)) = route c p s := by
  simp only [orderMap,Equiv.trans_apply,arrange_slot,leaves_slot,flips_slot]
  rfl

theorem orderMap_injective : Function.Injective (@orderMap r) := by
  rintro ⟨c,p,a,b,w⟩ ⟨d,q,a',b',v⟩ he
  obtain ⟨rfl,rfl⟩ := route_injective (a := c) (p := p) (b := d) (q := q) fun s => by
    rw [← order_slot c p a b w,he,order_slot]
  simp only [orderMap] at he
  have hl := cancel_perm he
  have ha : a = a' := by
    have H : leaves r a b (extraA 0) = leaves r a' b' (extraA 0) :=
      DFunLike.congr_fun hl (extraA 0)
    rw [leaves_extraA,leaves_extraA] at H
    cases a <;> cases a' <;> simp [coreA,extraA] at H ⊢
  have hb : b = b' := by
    have H : leaves r a b (extraB 0) = leaves r a' b' (extraB 0) :=
      DFunLike.congr_fun hl (extraB 0)
    rw [leaves_extraB,leaves_extraB] at H
    cases b <;> cases b' <;> simp [coreB,extraB] at H ⊢
  subst a' b'
  rw [flips_injective (cancel_perm hl)]

theorem Tight.order {π : Equiv.Perm (Vertex 1 r)} (ht : Tight π) :
    ∃ o : Orders r, orderMap o = π := by
  obtain ⟨c,p,hp⟩ := ht.routing
  let ρ := arrange c p
  have he (v : Vertex 1 r) : slot ((π.trans ρ.symm) v) = slot v := by
    apply (JainA08Graph.routing c p).injective
    change route c p (slot (ρ.symm (π v))) = route c p (slot v)
    rw [← arrange_slot,← hp]
    exact congrArg slot (ρ.apply_symm_apply _)
  obtain ⟨a,b,w,hw⟩ := leaves_of_paired (undo_paired ht.paired (arrange_move c p)) he
  exact ⟨(c,p,a,b,w),restore_perm hw⟩

theorem order_coeff (o : Orders r) :
    MvPolynomial.coeff (packed r) (identified (orderMap o)) = (-1:ℂ)^r.choose 2 := by
  rcases o with ⟨c,p,a,b,w⟩
  exact canonical_move ((leaves_move r a b).trans (arrange_move c p)) w

theorem card_orders (r : ℕ) : Fintype.card (Orders r) = 2^r * (32*r.factorial) := by
  simp only [Orders,Fintype.card_prod,Fintype.card_fun,card_slot,Fintype.card_bool,
    Fintype.card_perm,Fintype.card_fin,pow_add]
  ring

end FQHEResearch.JainA08Graph
