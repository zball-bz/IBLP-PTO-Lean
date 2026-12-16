import ZThree.Description

/-! The canonical order inside a stratum in terms of the earliest
description. Both the order test and its invariance are expressed
entirely in object terms. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OneY.PairPTO.ACA
variable {M : Model} {D : Basis M} {S : Space D}
    {a b c d x y : Obj D} {i j : M.N} {p : Clause}

theorem tied (h : ¬Prior i a b j c d) (k : ¬Prior j c d i a b) :
    i=j ∧ a=c ∧ b=d := by
  have u : i=j := by
    exact D.B.ar.linear.trichotomous i j (fun m => h (.inl m)) (fun m => k (.inl m))
  subst j
  have v : a=c := by
    rcases tri a c with t|rfl|t
    · exact (h (.inr ⟨rfl,.inl t⟩)).elim
    · rfl
    exact (k (.inr ⟨rfl,.inl t⟩)).elim
  subst c
  refine ⟨rfl,rfl,?_⟩
  rcases tri b d with t|rfl|t
  · exact (h (.inr ⟨rfl,.inr ⟨rfl,t⟩⟩)).elim
  · rfl
  exact (k (.inr ⟨rfl,.inr ⟨rfl,t⟩⟩)).elim

theorem Principal.unique (h : Principal S x i a b) (k : Principal S x j c d) :
    i=j ∧ a=c ∧ b=d := tied (k.2 _ _ _ h.1) (h.2 _ _ _ k.1)

variable [Adequate D]
theorem principal_exists (u : ∃ x, Inside S x) (h : NewAt S x) :
    ∃ i a b, Principal S x i a b := by
  obtain ⟨i,a,b,t,p,v⟩ := active_tag u h
  exact ⟨i,_,_,t.principal v⟩

theorem Principal.compare (m : NewAt S x) (n : NewAt S y)
    (h : Principal S x i a b) (k : Principal S y j c d) :
    before x y ↔ Prior i a b j c d := by
  have u := show ∃ z, Inside S z from ⟨_,h.1.1⟩
  obtain ⟨l,g,r,v,p,q⟩ := active_tag u m
  obtain ⟨e,t,w,f,a',d'⟩ := active_tag u n
  obtain ⟨rfl,rfl,rfl⟩ := (v.principal q).unique h
  obtain ⟨rfl,rfl,rfl⟩ := (f.principal d').unique k
  exact (v.compare f).trans (request_order _ _ _ _ _ _)

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {S : Space D}
    {a b x A t : Obj D} {i : M.N} {p : Clause}

theorem Principal.minimum (h : Principal S x i a b) (k : Acts D i p) (r : Result S p a b x) :
    First (LeftParam p (ordinal S) x) a ∧ First (RightParam p (ordinal S) x a) b := by
  have u := (before_ordinal _ _).mpr h.1.1
  have v := (before_ordinal _ _).mpr h.1.2.1
  have q := extension_iff.mpr r
  refine ⟨⟨⟨u,_,v,q⟩,?_⟩,⟨⟨v,q⟩,?_⟩⟩
  · rintro c l ⟨m,d,n,g⟩
    exact h.2 i c d ⟨(before_ordinal _ _).mp m,(before_ordinal _ _).mp n,
      p,k,extension_iff.mp g⟩ (.inr ⟨rfl,.inl l⟩)
  rintro d l ⟨m,g⟩
  exact h.2 i a d ⟨h.1.1,(before_ordinal _ _).mp m,p,k,extension_iff.mp g⟩
    (.inr ⟨rfl,.inr ⟨rfl,l⟩⟩)

theorem Principal.parameters {T : Space D} (h : Principal S x i a b)
    (k : Knows (level T) t) (v : mem (ordinal S) t) (u : mem x t) (l : S < T) :
    mem a t ∧ mem b t := by
  obtain ⟨p,g,r⟩ := h.1.2.2
  have q := h.minimum g r
  exact k.2.2 p g.1 _ _ _ _ v u ((mem_level _ _).mpr (h.1.1.up l.1))
    ((mem_level _ _).mpr (h.1.2.1.up l.1)) q.1 q.2

#print axioms Principal.parameters
#print axioms Principal.compare
end GapStudy.ThreeSort.Local.Obj
