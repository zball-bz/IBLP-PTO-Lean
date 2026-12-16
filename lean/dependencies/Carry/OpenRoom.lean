/-
Proofs adapted from BareGap/Gate in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
Instead of requiring each search stage to be closed under finite operations, put just the old parameters in it and reserve a fixed number of additional successors.
-/
import Carry.OpenLimit

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}


open Levels.History
open Reglue (Horizon)
variable {M : Horizon H} {u b v w x y z h o : U}

structure Room (H : HeadData V) (u x : U) : Prop where
  h : Mem V H.height u
  a : Mem V H.carrier u
  one : ∃ v w z, Step V u v ∧ Step V v w ∧ Step V w z ∧ Step V z x

namespace Room
variable (g : Room H u x)
include g
theorem earlier : Mem V u x := by
  obtain ⟨v,w,z,l,t,r,q⟩ := g.one
  exact q.sub H (r.sub H (t.sub H (l.level H g.h)))

theorem params (t : U) (e : Local.Safe H t) : Mem V t x := by
  obtain ⟨v,w,z,f,p,r,q⟩ := g.one
  apply q.sub H
  apply r.sub H
  apply p.sub H
  cases e with
  | old h => exact f.sub H (f.tr _ g.a _ ((H.old _).mp h))
  | height => exact f.sub H g.h
  | carrier => exact f.sub H g.a
  | enlarged l =>
    obtain ⟨j,m,t⟩ := f.add g.h g.h
    exact (Canonical.ext H j _ fun y => (t y).trans (l y).symm) ▸ m

theorem space (A : Raw (Tests V)) (d : ℕ) (s : Addr H r) (y : Axis H) :
    ∃ z, Mem V z x ∧ Record d A z s y := by
  obtain ⟨v,w,b,l,t,m,q⟩ := g.one
  have hold (p : Axis H) : Mem V p.val u := by
    rcases p.prop with e|e
    · exact l.tr _ g.h _ e
    exact e.symm ▸ g.h
  have n := l.tr _ g.a _ ((H.old _).mp (H.num_old (Sentence.num A s.band.val)))
  obtain ⟨a,av,f⟩ := l.pair t n (hold s.target)
  obtain ⟨c,cv,h⟩ := l.pair t (hold (stamp d s)) (hold y)
  obtain ⟨z,mz,e⟩ := m.pair q av cv
  exact ⟨z,mz,Quad.make e f h⟩

theorem build (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (u' : M.Cell x) {s : Addr H r}
    (past : ∀ t, Live d t → t < s → Has d A u t) :
    Has d A M.last s := by
  obtain ⟨b,e,v,t,row,step⟩ := u'.more
  obtain ⟨w,l,m⟩ := Local.write_graph P D h d s u x b v t u'.trans g.params g.earlier row step
  refine ⟨w,e.sub _ l,finish h past ?_ m⟩
  exact fun y _ _ f _ => g.space A d y f
end Room

theorem reserve (e : M.Cell u) (m : Mem V H.height u) (n : Mem V H.carrier u) :
    ∃ x, M.Cell x ∧ Room H u x := by
  obtain ⟨v,a,l⟩ := e.succ
  obtain ⟨w,b,h⟩ := a.succ
  obtain ⟨r,c,g⟩ := b.succ
  obtain ⟨x,t,k⟩ := c.succ
  exact ⟨x,t,m,n,v,w,r,l,h,g,k⟩

#print axioms Room.build
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
