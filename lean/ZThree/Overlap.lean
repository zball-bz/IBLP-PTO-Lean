import ZThree.FullHull

/-! The fixed part of a countable hull. Its intersection with
the first uncountable stage is the complete smaller stage indexed
by the image of the first uncountable ordinal.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A B L : Space D} {t i x : Obj D} {f : Obj D → Obj D} {r : ℕ}

theorem FullBelow.fix (u : W.has (ordinal K)) (m : FullBelow K t)
    (C : Condensed W A B t f) (p : mem x t) (q : Inside K x) : f x=x := by
  obtain ⟨b,v,e⟩ := ((Mark.id W).mem (Mark.const (Scope.lower_level u))).sep C.dom
  have sub : Sub b t := fun _ w => ((e _).mp w).1
  have tr : Trans b := by
    intro y j z l
    obtain ⟨p,q⟩ := (e _).mp j
    have h := (mem_level _ _).mp q
    exact (e _).mpr ⟨m y p h _ l,(mem_level _ _).mpr (h.down l)⟩
  exact C.rule.fixes C.graph v tr sub _ ((e _).mpr ⟨p,(mem_level _ _).mpr q⟩)

theorem fixed_segment (u : W.has (ordinal K)) (m : FullBelow K t)
    (C : Condensed W A B t f) (k : mem (ordinal K) t) (e : f (ordinal K)=ordinal L) :
    Inside L x ↔ mem x t ∧ Inside K x := by
  have a := C.levels K L k e
  constructor
  · intro h
    obtain ⟨y,⟨p,q⟩,rfl⟩ := a.onto _ h
    rw [m.fix u C p q]
    exact ⟨p,q⟩
  rintro ⟨p,q⟩
  exact m.fix u C p q ▸ a.image x ⟨p,q⟩

theorem fixed_ordinal (u : W.has (ordinal K)) (m : FullBelow K t)
    (C : Condensed W A B t f) (k : mem (ordinal K) t) (e : f (ordinal K)=ordinal L) :
    mem i (ordinal L) ↔ mem i t ∧ mem i (ordinal K) := by
  rw [mem_ordinal,fixed_segment u m C k e,mem_ordinal,and_assoc]

theorem next_below (v : Limit A) (s : mem x (ordinal A)) :
    mem (adj x x) (ordinal A) := by
  obtain ⟨y,h,q⟩ := (limit_iff A).mpr v |>.2.2 x s
  have t : Sub (adj x x) y := fun _ l =>
    ((mem_adj _ _ _).mp l).elim ((ordinal_ord _).2 _ h _ q _) (fun e => e.symm ▸ q)
  have o := member_ord (ordinal_ord _) s
  rcases ordinal_subset (ord_adj o) (member_ord (ordinal_ord _) h) t with u|u
  · exact (ordinal_ord A).1 _ h _ u
  exact u.symm ▸ h

theorem hull_limit (u : Limit A) (v : ClosedNext t) (C : Condensed W A B t f)
    (p : mem x t) (h : Ordinal x) : Limit B := by
  have b := C.coneMap.image p ((mem_ordinal _ _).mpr ⟨C.inside p,h⟩)
  refine space_limit ⟨_,b⟩ ?_
  intro i m
  obtain ⟨j,k,d,rfl⟩ := (C.coneMap _).mp m
  have z := v j k
  exact ⟨_,C.coneMap.image z (next_below u d),(C.member k z).mpr (self_adj _)⟩

theorem fixed_limit (h : Working W (r+1) (ordinal K)) (m : FullBelow K t)
    (v : ClosedNext t) (C : Condensed W A B t f) (k : mem (ordinal K) t)
    (e : f (ordinal K)=ordinal L) (o : mem (omegaObj D) t) :
    Limit L ∧ counts D < L ∧ L < B := by
  have q (i) := fixed_ordinal (i:=i) h.first.1 m C k e
  have b := (q _).mpr ⟨o,h.omega_lt⟩
  have d := C.coneMap.image k ((mem_ordinal _ _).mpr ⟨C.inside k,ordinal_ord _⟩)
  refine ⟨space_limit ⟨_,b⟩ ?_,ordinal_lt.mp b,ordinal_lt.mp (e ▸ d)⟩
  intro i l
  obtain ⟨a,u⟩ := (q _).mp l
  exact ⟨_,(q _).mpr ⟨v i a,h.succ_lt u⟩,self_adj _⟩

#print axioms fixed_segment
#print axioms fixed_limit
end GapStudy.ThreeSort.Local.Obj
