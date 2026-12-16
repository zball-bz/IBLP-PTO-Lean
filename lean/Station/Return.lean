import Station.Retention

/-! One physical restoration theorem suffices for both direct calls
and opening saved definitions. The low-marker variant restricts what
can be carried from the caller. -/
namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m s : ℕ} {a b c : Mark m} {f : Move a b}

theorem same_weaker (t : Mark.same a b) : Continues 0 a b := by
  refine ⟨?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  intro i x p
  cases i
  · exact Mark.prev_same p t
  exact Mark.same_same p t

namespace Geometry
variable (G : Geometry m)

def Starts (w : G.W) (o : Mark m) := o=G.atM w ∨ Earlier o (G.atM w)

def Back (s : ℕ) (u w : G.W) {o a : Mark m} (l : Move o a) :=
  ∃ v, ∃ k : G.Step u v, G.Strong u v k ∧ G.pay u ≤ G.pay v ∧
    G.height v < G.height w ∧ G.Retained w v ∧ Continues s a (k.act o) ∧
      ∀ x, Earlier x o → k.act x=l.act x

def Restore :=
  ∀ ⦃u w⦄, G.stored u w → ∀ ⦃s o⦄, G.Starts u o → ∀ l : Move o (G.atM w),
    Arc s l → G.Back s u w l

def Retreat :=
  ∀ ⦃u w⦄, G.stored u w → ∀ ⦃o y⦄, (o=G.atM u ∨ Mark.same o (G.atM u)) →
    Mark.same y (G.atM w) → ∀ l : Move o y, Connection l → G.Back 0 u w l

variable {G} {u w : G.W} (t : G.Ticks)

theorem Restore.command (h : G.Restore) (l : G.stored u w) (f : G.Step u w) (r : Arc s f) :
    (G.atlas t).Head s u w f := by
  obtain ⟨v,k,p,a,b,d,g,e⟩ := h l (.inl rfl) f r
  rw [p.can.head] at g
  refine ⟨v,⟨k,p⟩,a,b,g.move,d.access t b.le g,?_⟩
  intro x y
  exact (e x y).trans (g.unmoved _ (f.prev y)).symm

theorem Restore.main (h : G.Restore) (l : G.stored u w)
    {o y : Mark m} {c : Move o (G.atM u)} {k : Move o y} {d : Move y (G.atM w)}
    (a : Arc m c) (b : Connection k) (e : Arc m d) :
    (G.atlas t).Main u w c k d := by
  obtain ⟨v,j,p,sz,lt,kept,g,q⟩ := h l (.inr a.prev) _ (b.next e)
  obtain ⟨x,mn,u⟩ := p.can.align _ a.prev _ a
  refine ⟨v,⟨j,p⟩,sz,lt,g.move.thenDo x,kept.through t lt.le g mn,?_⟩
  intro z h
  exact (u z h).symm.trans (congrArg x.act ((q z h).trans (g.unmoved _ ((k.thenDo d).prev h)).symm))

theorem Retreat.gate (h : G.Retreat) (l : G.stored u w)
    {o y : Mark m} (p : o=G.atM u ∨ Mark.same o (G.atM u)) (a : Mark.same y (G.atM w))
    (k : Move o y) (e : Connection k) : (G.atlas t).GateReturn u w k := by
  obtain ⟨v,j,t',sz,lt,kept,g,q⟩ := h l p a k e
  have b : Continues 0 y (G.atM v) := by
    rcases p with rfl|p
    · rwa [t'.can.head] at g
    exact g.trans (same_weaker (j.prior (i:=true) p))
  refine ⟨v,⟨j,t'⟩,sz,lt,b.move,handles t lt.le (kept.marks (fun _ r => b.unmoved.link r)),?_⟩
  exact fun x d => (q x d).trans (b.unmoved _ (k.prev d)).symm

#print axioms Restore.main
#print axioms Retreat.gate
end Geometry
end GapStudy.Station
