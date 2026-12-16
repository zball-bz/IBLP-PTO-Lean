import ZThree.ReadRequest

/-! Simultaneous reflection of one full board. The same request
covers every old position, link and nonempty ray lying in the
image. Unconstrained values need only exist. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

variable {z₀ α β : Obj D} {ψ : Query}

def Answers (t : History.TrueArithmetic M) (v : Generic W K P) (G : Obj D) (θ ψ : Query) :=
  ∀ ⦃b i x y⦄, W.has b → v.position b → Here i → before x b → before y b →
    (v.verifies G θ ψ b i x y ↔ v.marking (G:=G) θ b i y ∧ Report t x y)

theorem answers_of [_root_.Countable M.R] [_root_.Countable M.F]
    (h : Engine.Tests G ψ (program t H).request) (v : Generic W K P) (θ : Query) :
    Answers t v G θ ψ := fun _ _ _ _ a b i x y => h v θ a b i x y

theorem reflect_board [_root_.Countable M.R] [_root_.Countable M.F]
    (p : Plays t H v θ) (f : Answers t v G θ ψ) (a : Win v G θ β i d)
    (k : Guide v G θ ψ z₀ α β g i) (m : W.has z₀) (z : Admits z₀) :
    ∃ s, Win v G θ α i s ∧ Mirrors t g d s := by
  have y := a.present
  have w := Scope.lower y k.gap
  have j := Scope.lower y k.graph
  have b := (a.visible p).board
  obtain ⟨h,q⟩ := request_graph H t a.owned j w k.left.allowed k.toSegment
  obtain ⟨r,u⟩ := q.sent H y m z k
  have e := trans u.bounds.2 k.graph
  have c := (f y k.right a.slot e a.before).mpr ⟨a.marking,q.correct b z k⟩
  obtain ⟨s,t'⟩ := k.reflects _ _ u ⟨_,c⟩
  have n := (f w k.left a.slot r t'.chosen.facts.2.2.1).mp t'
  exact ⟨s,⟨w,n.1⟩,q.mirrored b z k n.2⟩

structure Reflection (t : History.TrueArithmetic M) (g α β d s : Obj D) : Prop where
  same : sheet s=sheet d
  flags : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → (pos s i=α ↔ pos d i=β)
  pin : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → ∀ x, At g x (pos d i) → pos s i=x
  line : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → hot (digits D t) (sheet d) i →
    ∀ x, At g x (J d i) → J s i=x
  ray : ∀ i j, Ray (digits D t) (sheet d) 0 i j →
    ∀ x, At g x (rayAt d i j) → rayAt s i j=x

theorem expose (s : Mirrors t g (display β d) (display α u))
    (h : Paint t v d) (l : Paint t v u) (e : before g β) :
    Reflection t g α β d u := by
  obtain ⟨w,f,p,q,a⟩ := s
  erw [rebase_sheet,rebase_sheet] at w
  erw [rebase_sheet] at f p q a
  refine ⟨w,?_,?_,?_,?_⟩
  · intro i m
    exact (l.display_pos (w.symm ▸ m)).symm.trans ((f _ m).trans (h.display_pos m))
  · intro i m x k
    have t := w.symm ▸ m
    have low := trans k.bounds.2 e
    have w := (h.display_pos m (c:=β)).not.mpr (fun s => irrefl _ (s ▸ low))
    have n := ((l.display_pos t (c:=α)).not.mp ((f _ m).not.mpr w))
    have j := p i m x
    erw [h.display_old m low,l.base.relabel α (top D) t,retained n] at j
    exact j k
  · intro i n e x
    specialize q i n e x
    erw [rebase_J,rebase_J] at q
    exact q
  intro i j n x
  specialize a i j n x
  erw [rebase_ray,rebase_ray] at a
  exact a

#print axioms reflect_board

theorem Cert.reflect [_root_.Countable M.R] [_root_.Countable M.F]
    (a : Cert v G θ β i d) (p : Plays t H v θ) (f : Answers t v G θ ψ)
    (k : Guide v G θ ψ z₀ α β g i) (h : W.has β) (m : W.has z₀) (z : Admits z₀) :
    ∃ s, Cert v G θ α i s ∧ Reflection t g α β d s := by
  obtain ⟨w,x,u⟩ := reflect_board p f (a.literal p h) k m z
  have e := x.actual
  have j := (x.visible p).board.encode x.before
  refine ⟨_,e,expose ?_ (a.paint p h) (e.paint p x.present) k.graph⟩
  rw [j];exact u

def MapsTo (g α β x y : Obj D) := At g x y ∨ x=α ∧ y=β

theorem Reflection.read (r : Reflection t g α β d s) (a : Arith.Moves.on A (sheet d) n)
    {x : Obj D} (q : MapsTo g α β x (pos d n)) : pos s n=x :=
  q.elim (r.pin _ a _) fun b => ((r.flags _ a).mpr b.2).trans b.1.symm

#print axioms Cert.reflect
end GapStudy.ThreeSort.Local.Obj.Lab
