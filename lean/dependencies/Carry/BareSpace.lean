/-
Some proof steps adapted from BareGap/Gate in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareLevels

/-! Three successive open levels suffice inside one certified local packet. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Levels.History Endpoint
namespace Book
variable (D : Book H c)

theorem end_eq : D.last=D.L c := by
  obtain ⟨_,_,h⟩ := D.F.run.2.2.2.2
  exact D.F.unique h

theorem congr_run {g d : U} (m : Levels.Through V c i) (s : Runs V i g d) : d=D.L i := by
  obtain ⟨v,t,r⟩ := s.2.2.2.2
  exact D.F.unique ((coherent H s D.F.run (.inr rfl) m _ _ _).mp r)

theorem equation (m : Levels.Through V c i) : Equation V D.L i := by
  obtain ⟨v,t,k⟩ := D.F.rows _ m
  obtain ⟨_,_,_,e,r,f⟩ := D.F.run.2.2.2.1 _ _ _ _ k
  refine ⟨e,fun d x => (r d _).trans ?_,?_⟩
  · constructor
    · rintro ⟨j,l,a,v,u,g,hx⟩
      exact ⟨j,l,D.F.unique g ▸ hx⟩
    rintro ⟨j,l,hx⟩
    obtain ⟨d,u,p⟩ := D.F.rows j (.inl (m.down D.F.run.1 l))
    exact ⟨j,l,_,d,u,p,hx⟩
  intro j s d u p
  obtain ⟨w,z,h⟩ := D.F.rows _ (.inl (m.down D.F.run.1 s.1))
  obtain ⟨rfl,rfl⟩ := Truth.row_unique H p (D.F.run.2.2.2.1 _ _ _ _ h).2.2.1
  exact f _ s _ _ _ h

theorem space (m : Levels.Through V c i) (a : Mem V H.height i) (lim : Endpoint.Limit V i) :
    Truth.Partial.Space V (D.L i) := by
  have o := m.ord D.F.run.1
  have earlier (x : U) (e : Mem V x (D.L i)) : ∃ j, Mem V j i ∧ Mem V x (D.L j) :=
    ((D.equation m).limit ⟨fun h => h _ a,lim.no H o⟩ _).mp e
  intro x y h k
  obtain ⟨u,f,b⟩ := earlier _ h
  obtain ⟨v,h,d⟩ := earlier _ k
  have low (v) (l : Mem V v i) : Levels.Through V c v := .inl (m.down D.F.run.1 l)
  have both : ∃ z, Mem V z i ∧ Mem V x (D.L z) ∧ Mem V y (D.L z) := by
    by_cases a : Mem V u v
    · exact ⟨v,h,D.F.nested H _ _ a (low _ h) _ b,d⟩
    by_cases l : Mem V v u
    · exact ⟨u,f,b,D.F.nested H _ _ l (low _ f) _ d⟩
    obtain rfl := HeadClock.compareIn H o f h a l
    exact ⟨u,f,b,d⟩
  obtain ⟨z,g,p,q⟩ := both
  obtain ⟨v,w,h⟩ := lim.succ H o g
  obtain ⟨r,a,t⟩ := lim.succ H o w
  obtain ⟨s,l,k⟩ := lim.succ H o a
  exact ⟨_,_,_,_,p,q,D.step (low _ w) h,D.step (low _ a) t,D.step (low _ l) k,
    D.F.nested H _ _ l m⟩

structure Stop (H : HeadData V) (c p : U) : Prop where
  lim : Endpoint.Limit V p
  ht : Mem V H.height p
  cap : Mem V p c

theorem place (u : Pos H i j t) (m : Levels.Through V t H.height)
    (tp : Mem V t p) (pr : Mem V p r) (rb : Mem V r b)
    (fp : Stop H c p) (fr : Stop H c r) (fb : Stop H c b)
    (prev : HaveBefore H (D.L p) t) : Keeps H (D.L b) i j t := by
  have ordAt (x : U) (m : Mem V x c) := PairLex.member_ord D.F.run.1 m
  have early : Levels.Through V c t := .inl (D.F.run.1.1 _ fp.cap _ tp)
  have mt := ((D.trace _ (.inl fp.cap) (.inl fp.ht) t).mp tp).1
  have room := D.space (.inl fp.cap) fp.ht fp.lim
  obtain ⟨q,mq,nq⟩ := fr.lim.succ H (ordAt _ fr.cap) pr
  obtain ⟨s,ms,ns⟩ := fb.lim.succ H (ordAt _ fb.cap) rb
  have saved := place_both u (D.room (.inl fp.cap) fp.ht) mt (D.contains (.inl fp.cap) tp m)
    (D.equation early) prev (fun v e _ _ k => D.congr_run (.inl (early.down D.F.run.1 e)) k)
    (room.room H) (D.step (.inl (D.F.run.1.1 _ fr.cap _ mq)) nq)
    (D.space (.inl fr.cap) fr.ht fr.lim) (D.step (.inl (D.F.run.1.1 _ fb.cap _ ms)) ns)
    (D.F.nested H _ _ mq (.inl fr.cap)) (D.F.nested H _ _ ms (.inl fb.cap))
    ((D.space (.inl fb.cap) fb.ht fb.lim).room H |>.closed H)
  exact saved.kept (D.room (.inl fb.cap) fb.ht) u.left u.right
    (D.F.nested H _ _ ((ordAt _ fb.cap).1 _ rb _ pr) (.inl fb.cap) _ mt)

end Book
#print axioms Book.place
end OmegaY.PTO.Gap.Thin.Bare.Reglue
