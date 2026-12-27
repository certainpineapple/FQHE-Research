import FQHEResearch.JainA08GraphRootEdges

/-! The two endpoint triples have to fit into zero-edge stars. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

variable {r h l : ℕ}

noncomputable def identified (π : Vertex 1 r ≃ Vertex h l) : MvPolynomial (Site r) ℂ :=
  raw fun v => X (site (π.symm v))

theorem identified_adj {π : Vertex 1 r ≃ Vertex h l}
    (hn : identified π ≠ 0) (s : Slot 1 r) : Adj (π (coreA s)) (π (coreB s)) := by
  have he : site (π.symm (π (coreA s))) = site (π.symm (π (coreB s))) := by
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl
  unfold identified at hn
  exact ⟨gap_zero hn (congrArg X he),gap_zero hn (congrArg X he.symm)⟩

private theorem triple_star {x y z : Vertex h l} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hp : Adj x y) (hc : internal {x,y,z} ≤ 2) :
    slot z = slot x := by
  have H := triple_cost hxy hxz hyz hp
  simp only [internal, Finset.sum_insert (show x ∉ ({y,z} : Finset _) from by simp [hxy,hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) from by simp [hyz]),
    Finset.sum_singleton, wt_self, hp.1,hp.2] at hc
  apply H.2.mp
  omega

private theorem first_sites (v : Vertex 1 r) :
    site v ∈ ({lo,nearLo} : Finset _) ↔
      v = coreA big ∨ v = coreB big ∨ v = extraB 0 := by
  rcases v with ((u | i | j) | k) | ((u | i | j) | k)
  all_goals simp [site,coreSite,lo,nearLo,mid,nearHi,hi,Fin.ext_iff,coreA,coreB,big,extraB]
  all_goals omega

private theorem last_sites (v : Vertex 1 r) :
    site v ∈ ({nearHi,hi} : Finset _) ↔
      v = coreA (small 0) ∨ v = coreB (small 0) ∨ v = extraA 0 := by
  rcases v with ((u | i | j) | k) | ((u | i | j) | k)
  all_goals simp [site,coreSite,lo,nearLo,mid,nearHi,hi,Fin.ext_iff,coreA,coreB,small,extraA]
  all_goals omega

variable {π : Vertex 1 r ≃ Vertex h l}

theorem identified_first (hc : coeff (packed r) (identified π) ≠ 0) :
    slot (π (extraB 0)) = slot (π (coreA big)) := by
  have hn : identified π ≠ 0 := by intro hz; simp [hz] at hc
  apply triple_star (π.injective.ne (by simp [coreA,coreB]))
    (π.injective.ne (by simp [coreA,extraB])) (π.injective.ne (by simp [coreB,extraB]))
    (identified_adj hn big)
  let S : Finset (Site r) := {lo,nearLo}
  let T := ({π (coreA big),π (coreB big),π (extraB 0)} : Finset _)
  have ht (v : Vertex h l) : site (π.symm v) ∈ S ↔ v ∈ T := by
    rw [first_sites]
    simp only [T,Equiv.symm_apply_eq,Finset.mem_insert,Finset.mem_singleton]
  have H := (raw_interval (site ∘ π.symm) S T ht _ hc).1
  simp [S,packed_spec.1,packed_spec.2.1,show (lo : Site r) ≠ nearLo from by simp [lo,nearLo]] at H
  exact H

theorem identified_tight {σ : Equiv.Perm (Vertex 1 r)}
    (hc : coeff (packed r) (identified σ) ≠ 0) : Tight σ := by
  have hn : identified σ ≠ 0 := by intro hz; simp [hz] at hc
  refine ⟨identified_adj hn,?_,fun i _ => ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    let a := coreA (small 0 : Slot 1 r)
    let b := coreB (small 0 : Slot 1 r)
    let c := extraA (r := r) (0 : Fin 1)
    have hab := σ.injective.ne (show a ≠ b by simp [a,b,coreA,coreB])
    have hac := σ.injective.ne (show a ≠ c by simp [a,c,coreA,extraA])
    have hbc := σ.injective.ne (show b ≠ c by simp [b,c,coreB,extraA])
    apply triple_star hab hac hbc (identified_adj hn (small 0))
    let S : Finset (Site r) := {nearHi,hi}
    let T := ({σ a,σ b,σ c} : Finset _)
    have ht (v : Vertex 1 r) : site (σ.symm v) ∈ S ↔ v ∈ T := by
      rw [last_sites]
      simp only [T,a,b,c,Equiv.symm_apply_eq,Finset.mem_insert,Finset.mem_singleton]
    have H := (raw_interval (site ∘ σ.symm) S T ht _ hc).2
    have hcard : T.card = 3 := by simp [T, hab,hac,hbc]
    have hne : (nearHi : Site r) ≠ hi := by simp [nearHi,hi]
    rw [hcard,Finset.sum_insert (show nearHi ∉ ({hi} : Finset (Site r)) by simp [hne]),
      Finset.sum_singleton,packed_spec.2.2.2.1,packed_spec.2.2.2.2] at H
    change internal T ≤ 2
    omega
  · rw [Subsingleton.elim i 0]
    exact identified_first hc

end FQHEResearch.JainA08Graph
