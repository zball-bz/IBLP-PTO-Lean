import ZThree.GenericBounded

/-! Internal well-foundedness is preserved for all supported
predicates. Under a condition admitting an instance, minimize the
set of all possible instances below it in the ground model. The
resulting stronger condition rules out every smaller instance at
once. The resulting dense set is itself a ground set. -/
namespace GapStudy.ThreeSort.Local.Obj.Generic
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P p q a : Obj D} {v : Generic W K P}
    {X : Type} {τ : Input D X} {x y : X → Obj D}
    {Q : Obj D → Prop} {F R : Obj D → Obj D → Prop}

def Possible (P : Obj D) (F : Obj D → Obj D → Prop) (p x : Obj D) :=
  ∃ q, mem q P ∧ Sub p q ∧ F x q

def FirstForced (P a : Obj D) (F R : Obj D → Obj D → Prop) (p : Obj D) :=
  ∃ x, mem x a ∧ F x p ∧ ∀ y, mem y a → R y x → ¬Possible P F p y

theorem possible_cost (v : Generic W K P)
    (d : Delta W 1 (extra (OneArg D)) (fun z => F z.1 z.2))
    (t : Mark W τ x) (s : Mark W τ y) :
    Delta W 1 τ (fun u => Possible P F (x u) (y u)) := by
  refine Delta.exPart v.rules false (Mark.const v.force.has) ?_
  intro Y υ π m q b
  exact ((sub_plain (m.pull t) b).delta _).and v.rules
    (d.comp ((Subst.one (m.pull s)).bind b))

theorem first_slice (v : Generic W K P)
    (d : Delta W 1 (extra (OneArg D)) (fun z => F z.1 z.2))
    (h : W.has a) (r : LocalRelation W R) :
    Slice W P (FirstForced P a F R) := by
  refine v.rules.sep (b:=false) (v.rules.existsPart false (Mark.const h) ?_) v.force.has
  intro Y υ π m x b
  have p := m.pull (Mark.id _)
  refine v.rules.both ((d false).comp ((Subst.one b).bind p))
    (v.rules.forallPart false (Mark.const h) ?_)
  intro Z κ ρ l y u
  exact (((r u (l.pull b)).delta _).imp v.rules
    (v.possible_cost d (l.pull p) u).neg) false

theorem exists_first (v : Generic W K P)
    (d : Delta W 1 (extra (OneArg D)) (fun z => F z.1 z.2))
    (h : W.has a) (r : Well W a R) (u : mem p P)
    (k : ∃ x, mem x a ∧ F x p) :
    ∃ q, mem q P ∧ Sub p q ∧ FirstForced P a F R q := by
  obtain ⟨b,t,e⟩ := v.rules.sep (v.possible_cost d (Mark.const (v.force.owned u))
    (Mark.id W) false) h
  obtain ⟨x,m,l⟩ := k
  obtain ⟨y,n,w,c⟩ := r _ t ⟨x,m,(e _).mpr ⟨m,p,u,.refl _,l⟩⟩
  obtain ⟨_,q,i,j,f⟩ := (e _).mp w
  exact ⟨q,i,j,y,n,f,fun _ a b ⟨s,g,l,t⟩ =>
    c _ a b ((e _).mpr ⟨a,s,g,j.trans l,t⟩)⟩

theorem Supported.minimal (d : v.Supported (OneArg D) Q)
    (h : W.has a) (b : LocalRelation W R) (w : Well W a R)
    (k : ∃ x, mem x a ∧ Q x) :
    ∃ x, mem x a ∧ Q x ∧ ∀ y, mem y a → R y x → ¬Q y := by
  obtain ⟨F,c,g⟩ := d
  obtain ⟨x,m,u⟩ := k
  have t := fun z (l : mem z a) => g z (.one (Scope.down h l))
  obtain ⟨p,l,j⟩ := (t _ m).2.mpr u
  have d : Positive P (FirstForced P a F R) p := fun q a b =>
    v.exists_first c h w a ⟨x,m,(t _ m).1 p (v.legal l) j _ ⟨a,b⟩⟩
  obtain ⟨q,r,y,n,e,f⟩ := v.knows (v.first_slice c h b) l d
  refine ⟨y,n,(t _ n).2.mp ⟨q,r,e⟩,?_⟩
  intro z i s u
  obtain ⟨_,j,a⟩ := (t _ i).2.mpr u
  obtain ⟨_,_,b,c⟩ := v.extend r j
  exact f z i s ⟨_,b.1,b.2,(t _ i).1 _ (v.legal j) a _ c⟩

theorem Supported.induct (d : v.Supported (OneArg D) Q)
    (h : W.has a) (b : LocalRelation W R) (w : Well W a R)
    (step : ∀ x, mem x a → (∀ y, mem y a → R y x → Q y) → Q x) :
    ∀ x, mem x a → Q x := by
  intro x m
  by_contra e
  obtain ⟨y,t,u,k⟩ := d.neg.minimal h b w ⟨x,m,e⟩
  exact u (step y t fun z q a => not_not.mp (k z q a))

#print axioms Supported.induct
end GapStudy.ThreeSort.Local.Obj.Generic
