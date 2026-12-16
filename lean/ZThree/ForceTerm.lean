import ZThree.ForceGuard

/-! A ground term denotes an element of the current stage via a
definable unique graph. Substitution into a varying formula uses
universal implication, so it does not introduce a new density step
at the semantic interface. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {x y z : Γ.domain → Obj D}

structure Term (Γ : Context W K P G) (x : Γ.domain → Obj D) : Prop where
  inside : ∀ u, Inside (Γ.site u).stage (x u)
  graph : ∀ ⦃Δ : Context W K P G⦄ ⦃π : Δ.domain → Γ.domain⦄, Pull Δ Γ π →
    ∀ ⦃y⦄, Mark Δ y → Static Δ (fun v => x (π v)=y v)

theorem Mark.term (a : Mark Γ x) : Term Γ x :=
  ⟨a.inside,fun _ _ m _ h => (m.mark a).eq h⟩

namespace Term

theorem comp (t : Term Γ x) (m : Pull Δ Γ π) : Term Δ (fun z => x (π z)) :=
  ⟨fun z => by rw [m.same];exact t.inside _,fun _ _ n _ h => t.graph (m.trans n) h⟩

theorem use {R : Γ.domain → Obj D → Obj D → Prop} (t : Term Γ x)
    (h : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Represents Δ (fun z => R (π z) (y z))) :
    Represents Γ (fun u => R u (x u)) := by
  refine (all (R:=fun u y p => x u = y → R u y p) fun _ m y k =>
    Static.imp (t.graph m k) (h _ m y k)).congr ?_
  exact fun u _ _ => ⟨fun b => b _ (t.inside _) rfl,fun a _ _ e => e ▸ a⟩

theorem subst {Q : Γ.domain → Obj D → Prop} (t : Term Γ x)
    (h : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ y, Mark Δ y → Static Δ (fun z => Q (π z) (y z))) :
    Static Γ (fun u => Q u (x u)) :=
  t.use (R:=fun u y _ => Q u y) h

theorem eq (t : Term Γ x) (a : Term Γ y) : Static Γ (fun z => x z=y z) :=
  a.subst (Q:=fun u t => x u=t) fun _ m _ k => t.graph m k

theorem mem (t : Term Γ x) (a : Term Γ y) : Static Γ (fun z => Obj.mem (x z) (y z)) := by
  refine t.subst (Q:=fun u z => Obj.mem z (y u)) ?_
  intro Δ π m v b
  exact (a.comp m).subst (Q:=fun u z => Obj.mem (v u) z) fun _ n _ k => (n.mark b).mem k

theorem before (t : Term Γ x) (a : Term Γ y) : Static Γ (fun z => Obj.before (x z) (y z)) := by
  refine t.subst (Q:=fun u z => Obj.before z (y u)) ?_
  intro Δ π m v b
  exact (a.comp m).subst (Q:=fun u z => Obj.before (v u) z) fun _ n _ k => (n.mark b).before k

theorem signal (n : ℕ) (t : Term Γ x) (a : Term Γ y) :
    Represents Γ (fun u p => (Γ.site u).symbols n (x u) (y u) p) := by
  refine t.use (R:=fun u z p => (Γ.site u).symbols n z (y u) p) ?_
  intro Δ π m v b
  refine (a.comp m).use (R:=fun u z p => (Γ.site (π u)).symbols n (v u) z p) ?_
  intro Θ ρ l w k
  exact ((l.mark b).signal n k).congr fun u _ _ => by rw [(m.trans l).same];rfl

end Term
#print axioms Term.use
#print axioms Term.signal
end GapStudy.ThreeSort.Local.Obj.Engine
