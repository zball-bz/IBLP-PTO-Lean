import YNext.MultiSoloStep
import YNext.LeafSupply

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}


theorem Exchange.below (p : U.owner<E.cut) : E.shiftTime U=U :=
  Moment.equal (fixed p) rfl rfl rfl

theorem Linked.fixed_small (q : Linked (rise δ) m d s) (p : listed s i)
    (t : (stamp m s i).owner<brim B) : stamp m d i=stamp m s i :=
  (q.rev.tags _ p).trans (Exchange.below ((q.rev.ready _ p).1.resolve_right t.ne))

theorem Linked.lower_top (q : Linked (rise δ) m d s) (p : listed s i)
    (t : (stamp m s i).owner=brim B) : (stamp m d i).owner=δ.val := by
  rw [q.rev.own p,t]
  exact (rise δ).rev.move

theorem Lawful.before_start (a : Lawful m s) (h : listed s i)
    (t : start B.A (sheet s) i) (v : listed s j) (l : j< i) :
    (stamp m s j).owner<(stamp m s i).owner := by
  have p := (Moment.owner_le (a.strict v h l).le)
  exact lt_of_le_of_ne p fun e => a.no_start v h l e t

theorem Clear.reset (w : Clear T R s) (z : Game T R) (p : listed s i)
    (v : Origin U) (l : (stamp m s i).owner<U.owner) (u : j≠0) :
    ∃ d, sheet d=raise B.A (sheet s) i j ∧ Cut m s d ∧
      stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have t := trim_correct w.1.stem p 0 j 0 0
  have b : ¬hot B.A (raise B.A (sheet s) i j) i := fun z => t.endAt.hot.mp z rfl
  obtain ⟨d,e,q,h⟩ := new_cut (U:=U) w.1 (raise_prune w.1.stem p (.inr u)) t.canon
    (by rw [t.tip];exact .inr ⟨b,t.endAt.slot,v.2.2,.inl ⟨t.endAt.start.mpr u,l,v⟩⟩)
  exact ⟨d,e,q,h,q.clear z w⟩

theorem Clear.vertical_return (w : Clear T R s) (z : Game T R)
    (p : edge B.A (sheet s) i (tip B.A (sheet s))) (u : start B.A (sheet s) i)
    (l : (stamp m s i).owner=brim B) (v : j≠0) : ∃ d, Return T R s i j d := by
  obtain ⟨δ,n,x⟩ := z.lock s
  obtain ⟨d,h,t⟩ := x.lower z w n
  have b := w.1.advance p
  have q : (stamp m s (tip B.A (sheet s))).owner=brim B :=
    le_antisymm (Canonical.le_height B.H _) (l.symm.trans_le (Moment.owner_le b.le))
  have y := h.lower_top p.right q
  have y₀ : (stamp m d (tip B.A (sheet d))).owner<(stamp m s i).owner := by
    rw [←h.same,y,l];exact δ.property.2
  obtain ⟨f,e,c,a,g⟩ := t.reset z t.1.stem.top (w.1.begins p.left (.inr u)) y₀ v
  have s₀ := (trim_correct t.1.stem t.1.stem.top 0 j 0 0).tip
  have g₀ : tip B.A (sheet f)=tip B.A (sheet s) := by rw [e,s₀,h.same]
  refine ⟨f,by rw [e,h.same],g,by rw [←g₀,a],?_⟩
  intro r m₀ l₀
  have d₀ := (w.1.before_start p.left u m₀ l₀).trans_eq l
  have v' : listed d r := by rw [←h.domain];exact m₀
  have o := l₀.trans p.lt
  rw [c.keep _ (c.prune.inside v' (o.le.trans_eq g₀.symm)) (o.trans_eq g₀.symm),
    h.fixed_small m₀ d₀]

theorem Clear.long_return (w : Clear T R s) (z : Game T R)
    (p : edge B.A (sheet s) i (tip B.A (sheet s))) (c : slot B.A (sheet s) (tip B.A (sheet s))=1)
    (d : ¬hot B.A (sheet s) (tip B.A (sheet s))) (o : i=0 → start B.A (sheet s) i)
    (u : j≠0 ↔ start B.A (sheet s) i)
    (e : stamp m s i=atTop b A 0) (room : Reserve A 1) : ∃ f, Return T R s i j f := by
  by_cases t : start B.A (sheet s) i
  · exact w.vertical_return z p t (by rw [e];rfl) (u.mpr t)
  have a : j=0 := of_not_not (mt u.mp t)
  have v : 0< i := lt_of_le_of_ne (zero_bound B.A i) fun h => t (o h.symm)
  rw [a]
  exact LastPair.horizontal ⟨p,c,d,v,t⟩ w z e room

#print axioms Clear.vertical_return
#print axioms Clear.long_return
end
end YNext.Inside.Language.Multi
