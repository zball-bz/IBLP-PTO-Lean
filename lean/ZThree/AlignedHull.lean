import ZThree.InitialPart

/-! A countable hull and a meeting condition with exact length.
The generators may include any already given countable family of
objects of the large stage. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {P t p q i a : Obj D} {f : Obj D → Obj D}
    {J : Obj D → Obj D → Prop}

structure AlignedHull (W : Scope D) (K A B L : Space D) (P t : Obj D) (f : Obj D → Obj D)
    (q : Obj D) : Prop extends Condensed W A B t f where
  count : Countable W t
  full : FullBelow K t
  next : ClosedNext t
  omega : mem (omegaObj D) t
  kappa : mem (ordinal K) t
  delta : f (ordinal K)=ordinal L
  limitL : Limit L
  limitB : Limit B
  highL : counts D < L
  ltB : L < B
  smallB : B < K
  valid : mem q P
  length : domain q=ordinal L

namespace Forcing
variable (d : Forcing W K P)
include d

theorem seed (u : K < A) (k : mem p P)
    (v : W.has a) (s : Sub a (level A)) (c : Countable W a) :
    ∃ b, W.has b ∧ Sub b (level A) ∧ Countable W b ∧ Sub a b ∧ Sub (omegaObj D) b ∧
      mem (omegaObj D) b ∧ mem (ordinal K) b ∧ mem p b := by
  let w := d.data.toWorking
  let n := w.numbers
  let j := w.schemas
  have f := Scope.union (Scope.dbl v n.omega)
  have g := Scope.adj f n.omega
  have h := Scope.adj g w.first.1
  have a' := Scope.adj h (d.owned k)
  have b' := covers_union_two (omega_indices _) n.pairable j v n.omega c (Covers.refl n.omega)
  have m := countable_adj n j f n.omega b'
  have l := countable_adj n j g w.first.1 m
  have y := countable_adj n j h (d.owned k) l
  have ok := ((mem_ordinal _ _).mp w.omega_lt).1.up u.1
  have t := (d.inside k).up u.1
  have r := inside_ordinal.mpr u
  refine ⟨_,a',?_,y,?_,?_,?_,?_,?_⟩
  · intro x e
    simp only [mem_adj,subset_union] at e
    rcases e with (((b|b)|rfl)|rfl)|rfl
    · exact s _ b
    · exact (mem_level _ _).mpr (ok.down b)
    · exact (mem_level _ _).mpr ok
    · exact (mem_level _ _).mpr r
    exact (mem_level _ _).mpr t
  · intro x b
    simp only [mem_adj,subset_union]
    tauto
  · intro x b
    simp only [mem_adj,subset_union]
    tauto
  all_goals simp only [mem_adj];tauto

theorem aligned (u : W.has (ordinal A)) (l : High W K (ordinal A))
    (e : Achievable W (level A) (omegaObj D) P J)
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P) :
    ∃ B L t f q, AlignedHull W K A B L P t f q ∧ Sub a t ∧ Sub p q ∧ J t q := by
  obtain ⟨r,i,_⟩ := (high_iff u).mp l
  have n := d.data.numbers
  have s := stage_setting d.data.schemas n r (Scope.lower_level u) n.reservoir
  have v := (full_demand d.data.toWorking s i).and s (demand_successor s r)
  have x := (e.and s (d.unbounded s i)).and s (v.toGoal P)
  obtain ⟨z,zh,zm,zb,y,g,a',c',p'⟩ := d.seed i k w m b
  obtain ⟨B,t,f,q,C,t',count,h,mq,lq,n',⟨j,z'⟩,w',s'⟩ :=
    d.realize u l x zh zm zb k p'
  have a₀ := t' _ a'
  have c₀ := t' _ c'
  have g₀ := w' (g.trans t')
  obtain ⟨L,v⟩ := all_ordinals (C.ordinal c₀ (ordinal_ord _))
  obtain ⟨l',h',b'⟩ := fixed_limit d.data.toWorking g₀ s' C c₀ v.symm a₀
  have r' := hull_limit r s' C c₀ (ordinal_ord _)
  have e' := d.initial g₀ C c₀ v.symm n' z'
  exact ⟨B,L,t,f,q,⟨C,count,g₀,s',a₀,c₀,v.symm,l',r',h',b',
    ordinal_lt.mp h,mq,e'⟩,y.trans t',lq,j⟩

end Forcing

#print axioms Forcing.aligned
end GapStudy.ThreeSort.Local.Obj
