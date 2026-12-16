import ZThree.Overlap

/-! The meeting condition is exactly as long as the initial
ordinal part of the hull. The lower bound uses the dense request
to reach each specified countable ordinal; the upper bound uses
the absence of additional entries at fusion. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {P t μ p q i x : Obj D} {f : Obj D → Obj D}

def LongAt (K : Space D) (i p : Obj D) := mem i (ordinal K) → HasRow p i

theorem long_test (k : W.has (ordinal K)) : LocalRelation W (LongAt K) :=
  fun _ _ _ _ i p => (Plain.mem i (Mark.const k)).imp (row_plain p i)

theorem long_keep (K : Space D) (i P : Obj D) : Persistent P (LongAt K i) := by
  intro p _ h q v u
  obtain ⟨y,_,m⟩ := h u
  exact (show At q i y from v.2 _ m).row

theorem At.in_domain (h : At p i x) : mem i (domain p) :=
  (mem_domain _ _).mpr ⟨_,h⟩

theorem Forcing.long_dense (d : Forcing W K P) (i : Obj D) : Dense P (LongAt K i) := by
  intro p h
  by_cases m : mem i (ordinal K)
  · obtain ⟨q,t,k,r⟩ := d.long h m
    obtain ⟨y,n⟩ := (mem_domain _ _).mp r
    exact ⟨q,⟨t,k⟩,fun _ => (show At q i y from n).row⟩
  exact ⟨p,.refl h,fun t => (m t).elim⟩

def UnboundedIn (K : Space D) (t p : Obj D) :=
  ∀ i, mem i t → mem i (ordinal K) → mem i (domain p)

theorem Forcing.unbounded (d : Forcing W K P) (s : Setting W (level A) μ)
    (l : K < A) : Achievable W (level A) μ P (UnboundedIn K) := by
  have v : Sub P (level A) := fun _ h => (mem_level _ _).mpr ((d.inside h).up l.1)
  have q := (Track.one W _).achieve (J:=LongAt K) s d.has v
    (long_test d.data.first.1 (Mark.id W).fst (Mark.snd _ _))
    (fun i _ => long_keep _ i _) (fun i _ => d.long_dense _)
  refine q.weaken ?_
  intro t _ _ p _ m i r u
  obtain ⟨z,_,_,k,h⟩ := m i (.one r)
  obtain ⟨x,_,t⟩ := h u
  exact domain_sub k _ t.in_domain

theorem FullBelow.pair (v : FullBelow K t) (h : mem (Obj.pair x i) t)
    (k : Inside K (Obj.pair x i)) : mem x t ∧ mem i t := by
  have p := (mem_dbl _ (dbl x x) (dbl x i)).mpr (.inr rfl)
  have u := v _ h k _ p
  have y := v _ u (k.down p)
  exact ⟨y _ ((mem_dbl _ _ _).mpr (.inl rfl)),y _ ((mem_dbl _ _ _).mpr (.inr rfl))⟩

theorem Forcing.initial (d : Forcing W K P) (v : FullBelow K t)
    (C : Condensed W A B t f) (k : mem (ordinal K) t) (e : f (ordinal K)=ordinal L)
    (n : NoExtra P t p) (u : UnboundedIn K t p) : domain p=ordinal L := by
  refine extensional fun i => ?_
  rw [fixed_ordinal d.data.first.1 v C k e]
  refine ⟨?_,fun m => u _ m.1 m.2⟩
  intro m
  obtain ⟨q,t,h,l⟩ := n _ m
  obtain ⟨z,r⟩ := (mem_domain _ _).mp l
  have w := d.inside h
  exact ⟨(v.pair (v _ t w _ r) (w.down r)).1,d.smaller h l⟩

#print axioms Forcing.initial
end GapStudy.ThreeSort.Local.Obj
