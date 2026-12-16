import ZThree.ForceTerm

/-! Building small records and reading function graphs inside a
query. Membership specifications defining terms are checked at
the current level. Transitivity suffices to recover equality in
the ambient interpretation. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {x y z : Γ.domain → Obj D}
    {R : Γ.domain → Obj D → Obj D → Prop} {Q : Γ.domain → Obj D → Prop}

namespace Term

theorem build (t : ∀ u, Inside (Γ.site u).stage (x u))
    (h : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Static Δ (fun z => Obj.mem (y z) (x (π z)))) :
    Term Γ x := by
  refine ⟨t,?_⟩
  intro Δ π m y k
  refine Static.congr (Static.all (Q:=fun u w =>
      Obj.mem w (x (π u)) ↔ Obj.mem w (y u)) ?_) ?_
  · intro Θ ρ l z a
    exact (h _ (m.trans l) z a).iff (a.mem (l.mark k))
  intro u
  constructor
  · intro a
    refine extensional fun z => ?_
    have e : Inside (Δ.site u).stage (x (π u)) := by rw [m.same];exact t _
    exact ⟨fun l => (a z (e.down l)).mp l,fun l => (a z ((k.inside _).down l)).mpr l⟩
  intro e z _
  exact iff_of_eq (congrArg (Obj.mem z) e)

theorem double (t : Term Γ x) (a : Term Γ y) :
    Term Γ (fun u => dbl (x u) (y u)) :=
  build (fun u => in_double (Γ.site u).limit (t.inside u) (a.inside u))
    fun _ m _ b => Static.congr ((b.term.eq (t.comp m)).or (b.term.eq (a.comp m)))
      fun _ => (mem_dbl _ _ _).symm

theorem pair (t : Term Γ x) (a : Term Γ y) :
    Term Γ (fun u => Obj.pair (x u) (y u)) := (t.double t).double (t.double a)

theorem add (t : Term Γ x) (a : Term Γ y) :
    Term Γ (fun u => adj (x u) (y u)) :=
  build (fun u => in_adj (Γ.site u).limit (t.inside u) (a.inside u))
    fun _ m _ b => Static.congr ((b.term.mem (t.comp m)).or (b.term.eq (a.comp m)))
      fun _ => (mem_adj _ _ _).symm

theorem entry (a : Term Γ x) (b : Term Γ y) (c : Term Γ z) :
    Static Γ (fun u => At (x u) (y u) (z u)) := (b.pair c).mem a

theorem forallMem (a : Term Γ x) (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → (∀ z, Obj.mem (y z) (x (π z))) → Represents Δ (fun z => R (π z) (y z))) :
    Represents Γ (fun u p => ∀ y, Obj.mem y (x u) → R u y p) := by
  refine (all (R:=fun u y p => Obj.mem y (x u) → R u y p) ?_).congr ?_
  · intro Δ π m y t
    refine Static.guard (t.term.mem (a.comp m)) ?_
    intro Θ ρ l b
    exact h _ (m.trans l) _ (l.mark t) b
  exact fun u _ _ => ⟨fun b y l => b y ((a.inside _).down l) l,fun b y _ => b y⟩

theorem allMem (a : Term Γ x) (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → (∀ z, Obj.mem (y z) (x (π z))) → Static Δ (fun z => Q (π z) (y z))) :
    Static Γ (fun u => ∀ y, Obj.mem y (x u) → Q u y) :=
  a.forallMem (R:=fun u y _ => Q u y) h

theorem exMem (a : Term Γ x) (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → (∀ z, Obj.mem (y z) (x (π z))) → Static Δ (fun z => Q (π z) (y z))) :
    Static Γ (fun u => ∃ y, Obj.mem y (x u) ∧ Q u y) := by
  refine Static.congr (Static.ex (Q:=fun u y => Obj.mem y (x u) ∧ Q u y) ?_) ?_
  · intro Δ π m y t
    refine Static.both (t.term.mem (a.comp m)) ?_
    intro Θ ρ l b
    exact h _ (m.trans l) _ (l.mark t) b
  exact fun u => ⟨fun ⟨y,_,l,b⟩ => ⟨y,l,b⟩,
    fun ⟨y,l,b⟩ => ⟨y,(a.inside _).down l,l,b⟩⟩

end Term
#print axioms Term.entry
#print axioms Term.forallMem
end GapStudy.ThreeSort.Local.Obj.Engine
