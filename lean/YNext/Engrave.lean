import IBLP030
import Mathlib.Data.Countable.Basic

/-! Any countable well-founded strict partial order, with a countable
family of relations, fits literally inside the original 030 low positions.
There are no unintended predecessors. Every fully supported relation
in the designated family has an actual ink index at the given point. -/
namespace YNext.Engraving
open IBLP.WF030 IBLP.WF030.Pos
open Classical
noncomputable section

variable {α β : Type} [Countable α] [Countable β]

def code (a : α) := Slot.ask ((Countable.exists_injective_nat α).choose a) []

theorem inject : Function.Injective (code (α:=α)) := by
  intro a b e
  exact (Countable.exists_injective_nat α).choose_spec (Slot.ask.inj e).1

def read (α : Type) [Countable α] := Function.partialInv (code (α:=α))

theorem decoded (a : α) : read α (code a)=some a := Function.partialInv_left inject _

structure Plan (α β : Type) where
  lt : α→α→Prop
  wf : WellFounded lt
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  edge : β→α→α→Prop

namespace Plan
variable (P : Plan α β) {x y z : α} {a : Pos} {b : Low} {g : Graph}

def ink (i j k : Slot) :=
  ∃ (d : β) (x y : α), read β i=some d ∧ read α j=some x ∧ read α k=some y ∧ P.edge d x y

def kids (x : α) (rec : ∀ y, P.lt y x → Low) (i : Slot) : Option Low :=
  match read α i with
  | none => none
  | some y => if l : P.lt y x then some (rec y l) else none

def raw : α→Low := P.wf.fix (C:=fun _ => Low)
  (fun a rec => .mk (code a) (P.kids a rec) P.ink)

def children (x : α) := P.kids x (fun y _ => P.raw y)

theorem build (x : α) : P.raw x=.mk (code x) (P.children x) P.ink := by
  rw [raw,WellFounded.fix_eq];rfl

def pt (x : α) := Pos.lo (P.raw x)

theorem child_at (e : P.lt y x) : P.children x (code y)=some (P.raw y) := by
  rw [children,kids,decoded];exact dif_pos e

theorem child_iff (i : Slot) :
    P.children x i=some b ↔ ∃ y, read α i=some y ∧ P.lt y x ∧ b=P.raw y := by
  unfold children kids
  cases a : read α i with
  | none => simp
  | some y =>
    by_cases q : P.lt y x <;> simp [q,eq_comm]

theorem low_iff : lowStep b (P.raw x) ↔ ∃ y, P.lt y x ∧ b=P.raw y := by
  rw [P.build,lowStep]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨y,_,l,e⟩ := (P.child_iff i).mp h
    exact ⟨y,l,e⟩
  rintro ⟨y,l,rfl⟩
  exact ⟨_,P.child_at l⟩

theorem unique (e : P.pt x=P.pt y) : x=y := by
  have q := Pos.lo.inj e
  rw [P.build,P.build y] at q
  exact inject (Low.mk.inj q).1

theorem step (e : P.lt x y) : P.pt x<P.pt y :=
  Relation.TransGen.single ((P.low_iff).mpr ⟨_,e,rfl⟩)

theorem along (e : Relation.TransGen lowStep b (P.raw x)) :
    ∃ y, P.lt y x ∧ b=P.raw y := by
  induction x using P.wf.induction generalizing b with
  | h x ih =>
    cases e with
    | single t => exact P.low_iff.mp t
    | tail u t =>
      obtain ⟨v,l,rfl⟩ := P.low_iff.mp t
      obtain ⟨j,q,g⟩ := ih _ l u
      exact ⟨j,P.trans q l,g⟩

theorem below_iff : a<P.pt x ↔ ∃ y, P.lt y x ∧ a=P.pt y := by
  constructor
  · intro e
    cases a with
    | lo b =>
      obtain ⟨y,h,rfl⟩ := P.along (x:=x) (b:=b) e
      exact ⟨_,h,rfl⟩
    | _ => contradiction
  rintro ⟨y,l,rfl⟩
  exact P.step l

theorem lt_iff : P.pt x<P.pt y ↔ P.lt x y := by
  refine ⟨?_,P.step⟩
  intro h
  obtain ⟨v,l,e⟩ := P.below_iff.mp h
  rwa [P.unique e]


def drawn (d : β) : Graph := fun a b =>
  ∃ x y, P.edge d x y ∧ P.pt x=a ∧ P.pt y=b

theorem stored {d : β} (s : Supports (P.pt z) (P.drawn d)) :
    inkAt (P.raw z) (code d)=P.drawn d := by
  rw [P.build,inkAt,paint]
  funext a b
  apply propext
  constructor
  · rintro ⟨i,j,⟨⟨v,x,y,h,r,t,u⟩,e,f⟩,p,q⟩
    rw [decoded] at h
    have := Option.some.inj h
    subst v
    obtain ⟨b₀,w⟩ := Option.isSome_iff_exists.mp e
    obtain ⟨b₁,l⟩ := Option.isSome_iff_exists.mp f
    obtain ⟨x',r',_,ex⟩ := (P.child_iff i).mp w
    obtain ⟨y',t',_,ey⟩ := (P.child_iff j).mp l
    have ix := Option.some.inj (r.symm.trans r')
    have iy := Option.some.inj (t.symm.trans t')
    subst x';subst y';subst b₀;subst b₁
    rw [val,w] at p;rw [val,l] at q
    exact ⟨x,y,u,p,q⟩
  rintro ⟨x,y,e,rfl,rfl⟩
  obtain ⟨l,r⟩ := s (show P.drawn d (P.pt x) (P.pt y) from ⟨_,_,e,rfl,rfl⟩)
  have u := P.child_at (P.lt_iff.mp l)
  have v := P.child_at (P.lt_iff.mp r)
  exact ⟨code x,code y,⟨⟨d,x,y,decoded _,decoded _,decoded _,e⟩,
    by rw [u];rfl,by rw [v];rfl⟩,by rw [val,u];rfl,by rw [val,v];rfl⟩

theorem has {d : β} (s : Supports (P.pt z) (P.drawn d)) : Has (P.pt z) (P.drawn d) :=
  .inl ⟨_,_,.inl rfl,P.stored s⟩

#print axioms below_iff
#print axioms has

end Plan
end
end YNext.Engraving
