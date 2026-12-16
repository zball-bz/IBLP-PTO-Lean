import ZThree.Infinity

/-!
Typing guards for partial domains. Passing from the restricted
domain back to a raw code only conjoins the guard, without a choice
of representatives or a new family quantifier.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term restrict)
open Function
variable {M : Model} {X Y : Type} {Γ : Ctx M X} {P : X → Prop}
    {Q : {x // P x} → Prop} {b : Bool} {r : ℕ}

def Ctx.sub (Γ : Ctx M X) (P : X → Prop) : Ctx M {x // P x} :=
  ⟨restrict Γ.num P,restrict Γ.real P,restrict Γ.fam P⟩

theorem Map.sub (Γ : Ctx M X) (P : X → Prop) : Map (Γ.sub P) Γ Subtype.val :=
  ⟨fun h => h.sub P,fun h => h.sub P,fun h => h.sub P⟩

theorem Allowed.extend {u : {x // P x} → Env M} (a : Allowed (Γ.sub P) u) :
    ∃ v, Allowed Γ v ∧ ∀ x, u x=v x.val := by
  choose n hn en using fun i => Term.unsub (s:=Γ.num) (P:=P) (a.num i)
  choose k hk ek using fun i => Term.unsub (s:=Γ.real) (P:=P) (a.real i)
  choose f hf ef using fun i => Term.unsub (s:=Γ.fam) (P:=P) (a.fam i)
  refine ⟨fun x => ⟨fun i => n i x,fun i => k i x,fun i => f i x⟩,⟨hn,hk,hf⟩,?_⟩
  intro x
  have h : (u x).n = fun i => n i x.val := funext fun i => en i x
  have l : (u x).r = fun i => k i x.val := funext fun i => ek i x
  have p : (u x).f = fun i => f i x.val := funext fun i => ef i x
  dsimp only;rw [←h,←l,←p]

theorem Def.extend (q : Def b r (Γ.sub P) Q) :
    ∃ R, Def b r Γ R ∧ ∀ x, R x.val ↔ Q x := by
  obtain ⟨s,o,p,a,u,l,t⟩ := q
  obtain ⟨v,k,h⟩ := l.extend
  exact ⟨fun x => p.eval (v x),⟨s,o,p,a,v,k,fun _ => Iff.rfl⟩,
    fun x => by dsimp only;rw [←h];exact t x⟩

theorem Def.guard (p : Def b r Γ P) (q : Def b r (Γ.sub P) Q) :
    Def b r Γ (fun x => ∃ h : P x, Q ⟨x,h⟩) := by
  obtain ⟨R,v,e⟩ := q.extend
  exact (p.and v).congr fun x =>
    ⟨fun ⟨h,l⟩ => ⟨h,(e ⟨x,h⟩).mp l⟩,fun ⟨h,l⟩ => ⟨h,(e ⟨x,h⟩).mpr l⟩⟩

theorem dguard {A : ∀ x, P x → Prop} (p : Def b r Γ P)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ h : ∀ y, P (π y), Def b r Δ (fun y => A (π y) (h y))) :
    Def b r Γ (fun x => ∃ h, A x h) :=
  p.guard (Q:=fun x => A x.val x.property) (q _ (Map.sub Γ P) Subtype.property)

theorem guard {A : ∀ x, P x → Prop} (p : Simple Γ P)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ h : ∀ y, P (π y), Simple Δ (fun y => A (π y) (h y))) :
    Simple Γ (fun x => ∃ h, A x h) :=
  zero.mp (dguard (A:=A) (p.toDef true 0) (fun π m h => (q π m h).toDef _ _))

theorem guardAll {A : ∀ x, P x → Prop} (p : Simple Γ P)
    (q : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ h : ∀ y, P (π y), Simple Δ (fun y => A (π y) (h y))) :
    Simple Γ (fun x => ∀ h, A x h) :=
  (guard (A:=fun x h => ¬ A x h) p (fun π m h => (q π m h).neg)).neg.congr
    fun _ => by simp

#print axioms dguard
#print axioms guardAll
end GapStudy.ThreeSort.Local
