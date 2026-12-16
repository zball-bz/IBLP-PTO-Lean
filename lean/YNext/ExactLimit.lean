import YNext.Written

/-! Exact support criterion for the original Has predicate. Each
actual point in a positive band has an earlier auxiliary point with the same financial
coordinates. Applying the graph to this one point detects the whole
boundary, without assuming density of the fair order. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
namespace Tag
variable {u v w a b t : Tag r} {x₀ y₀ z₀ : Pos} {g h : Graph}


def pred (a : Tag r) := {a with real:=false}

theorem first (l : a.real=true) (k : 0<a.band) : a.pred.Before a :=
  .inr ⟨rfl,.inr ⟨rfl,k,.inr ⟨rfl,rfl,l⟩⟩⟩

theorem witness (l : u.real=true) (q : u.pred.Before v) :
    u=v ∨ u.Before v := by
  rcases q with b|⟨b,e⟩
  · exact .inr (.inl b)
  rcases e with e|⟨e,k,g⟩
  · exact .inr (.inr ⟨b,.inl e⟩)
  rcases g with g|⟨g,_,t⟩
  · exact .inr (.inr ⟨b,.inr ⟨e,k,.inl g⟩⟩)
  left
  change u.owner=v.owner at b
  change u.band=v.band at e
  change u.role=v.role at g
  have z := l.trans t.symm
  cases u;cases v;congr

theorem send_pred (C D : Cluster r 4) (a : Tag r) :
    send C D a.pred=(send C D a).pred := by
  by_cases e : a.owner=C <;> simp only [send,pred,e,if_true,if_false]

theorem real_send (C D : Cluster r 4) (a : Tag r) : (send C D a).real=a.real := by
  rw [send];split <;> rfl

theorem owner_send (e : u.owner=C) (D : Cluster r 4) : (send C D u).owner=D := by
  rw [swap e]

theorem has_of (p : C.Before D) (h : u.owner=C)
    (b : send C D u=v ∨ (send C D u).Before v) :
    Pos.Has v.pt (graphOf u.pt (rise C D)) := by
  apply (recorded p (.inr h)).mono
  rw [apply_rise]
  exact b.imp (congrArg pt) before

theorem has_iff (k : 0<u.band) (l : u.real=true) (p : C.Before D) (h : u.owner=C) :
    Pos.Has v.pt (graphOf u.pt (rise C D)) ↔
      send C D u=v ∨ (send C D u).Before v := by
  constructor
  · intro z
    have g : graphOf u.pt (rise C D) u.pred.pt (rise C D u.pred.pt) := ⟨before (first l k),rfl⟩
    have b := (z.facts.2 g).2
    rw [apply_rise,send_pred] at b
    exact witness ((real_send _ _ _).trans l) (prior_iff.mp b)
  intro b
  apply (recorded p (.inr h)).mono
  rw [apply_rise]
  exact b.imp (congrArg pt) before

end Tag

namespace Written
variable {L : ℕ→Tag r} {s : Board} (w : Written s L)
include w

theorem next (e : s.edge i j) (h : s.hot i) :
    let a := L (s.e i)
    (Tag.send a.owner (L i).owner a=L j ∨ (Tag.send a.owner (L i).owner a).Before (L j)) := by
  have z := (w.live.next e h).2.2
  have l := (w.live.link e.left h).fromSource.right
  rw [w.at_pos _ e.right,w.graph _ e.left h,w.at_pos _ l] at z
  have c := (w.live.link e.left h).fromSource
  have b := Tag.paid_band (w.red c.left c.right c.lt (w.live.link e.left h).boundary)
    (w.source e.left h)
  exact (Tag.has_iff b (w.real _ l) (w.jump _ e.left h) rfl).mp z
end Written

#print axioms Tag.has_iff
#print axioms Written.next
end
end YNext.Rates
