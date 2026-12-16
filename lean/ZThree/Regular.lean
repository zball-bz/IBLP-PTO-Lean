import ZThree.Separation

/-! Set foundation and the trichotomy of internal ordinals, proved
by searching for a least counterexample in each of two bounded domains. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} {S : Space D}
    {x y a b z : Obj D} {P : Obj D → Prop}

theorem least (a : Obj D) (e : ∃ z, mem z a) :
    ∃ x, mem x a ∧ ∀ y, before y x → ¬mem y a := by
  obtain ⟨S,t,rfl⟩ := rep a
  obtain ⟨F,p⟩ := unary_family D.B.low (P:=fun x => S.model.mem x t.val)
    (fun v => S.small.mem v (Term.const _))
  have w : ∃ x, S.model.has x ∧ M.upper x F := by
    obtain ⟨z,h⟩ := e
    obtain ⟨i,rfl⟩ := Inside.down (S:=S) (y:=place S t) ⟨t,rfl⟩ h
    exact ⟨i.val,i.property,(p _).mpr ((mem_at _ _).mp h)⟩
  obtain ⟨x,l,g,q⟩ := S.good.wf F w
  let i : S.Label := ⟨x,l⟩
  refine ⟨place S i,(mem_at _ _).mpr ((p _).mp g),?_⟩
  intro y h m
  obtain ⟨j,rfl⟩ := Inside.down (S:=S) (y:=place S t) ⟨t,rfl⟩ m
  exact q j.val j.property ((before_at _ _).mp h) ((p _).mpr ((mem_at _ _).mp m))

theorem regular (a : Obj D) (e : ∃ z, mem z a) :
    ∃ x, mem x a ∧ ∀ y, mem y x → ¬mem y a := by
  obtain ⟨x,m,h⟩ := least a e
  exact ⟨x,m,fun _ n => h _ (earlier n)⟩

theorem minimal (h : Filtered a P) (e : ∃ z, mem z a ∧ P z) :
    ∃ x, mem x a ∧ P x ∧ ∀ y, mem y x → mem y a → ¬P y := by
  obtain ⟨u,t⟩ := h
  obtain ⟨z,m⟩ := e
  obtain ⟨x,p,k⟩ := regular u ⟨z,(t _).mpr m⟩
  exact ⟨x,((t _).mp p).1,((t _).mp p).2,fun _ l h b => k _ l ((t _).mpr ⟨h,b⟩)⟩

theorem member_ord (o : Ordinal a) (m : mem x a) : Ordinal x :=
  ⟨o.2 _ m,fun _ l => o.2 _ (o.1 _ m _ l)⟩

theorem no_self (x : Obj D) : ¬mem x x := fun h => irrefl x (earlier h)

variable [Adequate D]
noncomputable section
def adj (x y : Obj D) := union (dbl x (dbl y y))

theorem mem_adj (x y z : Obj D) : mem z (adj x y) ↔ mem z x ∨ z=y := by
  simp only [adj,mem_union,mem_dbl]
  constructor
  · rintro ⟨_,rfl|rfl,m⟩
    · exact .inl m
    exact .inr (or_self_iff.mp ((mem_dbl _ _ _).mp m))
  rintro (m|rfl)
  · exact ⟨x,.inl rfl,m⟩
  exact ⟨_,.inr rfl,(mem_dbl _ _ _).mpr (.inl rfl)⟩

theorem self_adj (a : Obj D) : mem a (adj a a) := (mem_adj _ _ _).mpr (.inr rfl)

theorem ord_adj (o : Ordinal a) : Ordinal (adj a a) := by
  constructor
  · intro x m y l
    rcases (mem_adj _ _ _).mp m with h|rfl
    · exact (mem_adj _ _ _).mpr (.inl (o.1 _ h _ l))
    exact (mem_adj _ _ _).mpr (.inl l)
  intro x m
  rcases (mem_adj _ _ _).mp m with h|rfl
  · exact o.2 _ h
  exact o.1

theorem comparable (o : Ordinal a) (p : Ordinal b) : mem a b ∨ a=b ∨ mem b a := by
  let bad := fun x y : Obj D => ¬mem x y ∧ x≠y ∧ ¬mem y x
  have d {f g : Obj D → Obj D} {t : Obj D} (h : Column t f) (l : Column t g) :
      Filtered t (fun z => bad (f z) (g z)) :=
    (Column.test (Atom.mem D) h l).neg.and
      ((Column.test (Atom.eq D) h l).neg.and (Column.test (Atom.mem D) l h).neg)
  by_contra! q
  let A := adj a a
  let B := adj b b
  have da : Filtered A (fun x => ∃ y, mem y B ∧ bad x y) :=
    Filtered.project (d (Column.project true A B) (Column.project false A B))
  obtain ⟨x,h,e,f⟩ := minimal da ⟨a,self_adj _,b,self_adj _,q⟩
  obtain ⟨y,k,m,g⟩ := minimal (P:=bad x) (d (Column.const B x) (Column.id B)) e
  apply m.2.1
  refine extensional fun z => ⟨fun u => ?_,fun u => ?_⟩
  · by_contra v
    apply f z u ((ord_adj o).1 _ h _ u)
    exact ⟨y,k,v,fun e => m.2.2 (e ▸ u),fun w => m.2.2 ((ord_adj o).2 _ h _ u _ w)⟩
  by_contra v
  apply g z u ((ord_adj p).1 _ k _ u)
  exact ⟨fun w => m.1 ((ord_adj p).2 _ k _ u _ w),fun e => m.1 (e.symm ▸ u),v⟩

theorem ordinal_subset (o : Ordinal a) (p : Ordinal b)
    (sub : ∀ z, mem z a → mem z b) : mem a b ∨ a=b := by
  rcases comparable o p with h|e|h
  · exact .inl h
  · exact .inr e
  exact (no_self _ (sub b h)).elim

theorem ord_before (o : Ordinal a) (p : Ordinal b) :
    before a b ↔ mem a b := by
  refine ⟨fun w => ?_,earlier⟩
  rcases comparable o p with h|e|h
  · exact h
  · exact (irrefl _ (e ▸ w)).elim
  exact (irrefl _ (trans w (earlier h))).elim

end
#print axioms regular
#print axioms comparable
end GapStudy.ThreeSort.Local.Obj
