import YNext.MultiProject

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


theorem Cut.clear (c : Cut m s d) (a : Game T R) (w : Clear T R s) :
    Clear T R d := by
  refine clear_reflect (M:=fun d s => Cut m s d) ?_ c w (c.lawful w.1)
    (fun _ _ t => t.prune.raw) ?_
  · apply a.internal
    intros
    vector_game
  intro d s c w k g q
  obtain ⟨f,t,b⟩ := w.play (c.call w.1 a q)
  obtain ⟨h,u,r⟩ := c.extend t w.1 q.1.1
  exact ⟨h,f,u,r,b⟩

theorem Cut.claim (c : Cut m s d) (a : Game T R) (w : R U s) (y : Under V d) : R V d :=
  (a.read _ _).mpr ⟨y,c.clear a ((a.read _ _).mp w).2⟩

namespace Clear
variable (w : Clear T R s) (a : Game T R)
include w a

theorem erase_at (p : listed s i) :
    ∃ d, sheet d=erase B.A (sheet s) i ∧ Clear T R d ∧
      ∀ j, listed d j → stamp m d j=stamp m s j := by
  have h := trim_correct w.1.stem p (slot B.A (sheet s) i) (flag B.A (sheet s) i) 0 0
  have q := endpoint_flag h.endAt
  obtain ⟨d,b,c,e⟩ := new_cut (U:=stamp m s i) w.1 (erase_prune w.1.stem p) h.canon
    (by rw [h.tip];exact .inl ⟨q.2,q.1,rfl⟩)
  refine ⟨d,b,c.clear a w,fun j z => ?_⟩
  rcases ((c.lawful w.1).stem.max _ z).eq_or_lt with r|r
  · rw [r,e,b,h.tip]
  exact c.keep _ z r

theorem lower_at (p : Ray B.A (sheet s) j j i) :
    ∃ d, sheet d=lower B.A (sheet s) i j ∧ Clear T R d ∧
      ∀ k, listed d k → stamp m d k=stamp m s k := by
  obtain ⟨u,z,_⟩ := p.active
  have h := trim_correct w.1.stem u (slot B.A (sheet s) i) (flag B.A (sheet s) i) 1 j
  have q := endpoint_flag h.endAt
  obtain ⟨d,b,c,_⟩ := new_cut (U:=stamp m s i) w.1 (lower_prune w.1.stem u z p) h.canon
    (by rw [h.tip];exact .inl ⟨q.2,q.1,rfl⟩)
  exact ⟨d,b,c.clear a w,c.top (by rw [b,h.tip];exact h.endAt.hot.mpr (pos_one B.A).ne')⟩

theorem change_last (c : EndCase (sheet s) (sheet s) (tip B.A (sheet s))
    (stamp m s (tip B.A (sheet s))) U) :
    ∃ d, sheet d=sheet s ∧ Cut m s d ∧ stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have t : Prune B.A (sheet s) (sheet s) := by
    refine ⟨rfl,⟨fun _ _ _ => rfl,fun _ _ => Iff.rfl,?_⟩,w.1.stem.top,w.1.stem.max,?_⟩
    · exact fun _ _ => ⟨Iff.rfl,fun _=>rfl,fun _=>Iff.rfl,fun _=>Iff.rfl,fun _ _=>rfl⟩
    exact ⟨.inl ⟨rfl,Iff.rfl⟩,fun q => ⟨q,(w.1.route.link _ w.1.stem.top q).stack⟩⟩
  obtain ⟨d,e,q,b⟩ := new_cut w.1 t w.1.normal c
  exact ⟨d,e,q,b,q.clear a w⟩

end Clear

#print axioms Cut.clear
#print axioms Clear.change_last

namespace Clear
variable (w : Clear T R s) (a : Game T R)
include w a

theorem restart (p : listed s i) (v : Origin U) (l : (stamp m s i).owner<U.owner) :
    ∃ d, sheet d=raise B.A (sheet s) i 1 ∧ Cut m s d ∧
      stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have t := trim_correct w.1.stem p 0 1 0 0
  have b : ¬hot B.A (raise B.A (sheet s) i 1) i := fun z => t.endAt.hot.mp z rfl
  obtain ⟨d,e,q,h⟩ := new_cut (U:=U) w.1 (raise_prune w.1.stem p (.inr (pos_one B.A).ne')) t.canon
    (by rw [t.tip];exact .inr ⟨b,t.endAt.slot,v.2.2,.inl ⟨t.endAt.start.mpr (pos_one B.A).ne',l,v⟩⟩)
  exact ⟨d,e,q,h,q.clear a w⟩

theorem promote (p : listed s i) (v : (stamp m s i).slot=1)
    (l : Promote (stamp m s i) U) (u : U.slot=0) :
    ∃ d, sheet d=raise B.A (sheet s) i 0 ∧ Cut m s d ∧
      stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have h := (w.1.tone p).one.mp v
  have c : slot B.A (sheet s) i≠0 := h.trans_ne (pos_one B.A).ne'
  have z : 0< i := lt_of_le_of_ne (zero_bound B.A _) (fun e => c (by rw [←e,w.1.stem.first]))
  have t := trim_correct w.1.stem p 0 0 0 0
  have b : ¬hot B.A (raise B.A (sheet s) i 0) i := fun z => t.endAt.hot.mp z rfl
  obtain ⟨d,e,q,y⟩ := new_cut (U:=U) w.1 (raise_prune (o:=0) w.1.stem p (.inl c)) t.canon
    (by rw [t.tip];exact .inr ⟨b,t.endAt.slot,u,
      .inr ⟨fun y => t.endAt.start.mp y rfl,fun y => c (w.1.stem.begins _ p y),z,l⟩⟩)
  exact ⟨d,e,q,y,q.clear a w⟩

theorem increase (c : ¬hot B.A (sheet s) (tip B.A (sheet s)))
    (v : (stamp m s (tip B.A (sheet s))).slot=0)
    (l : Promote (stamp m s (tip B.A (sheet s))) U) (u : U.slot=0) :
    ∃ d, sheet d=sheet s ∧ Cut m s d ∧ stamp m d (tip B.A (sheet d))=U ∧ Clear T R d := by
  have z : ¬(tip B.A (sheet s)=0 ∨ start B.A (sheet s) (tip B.A (sheet s))) := by
    intro h
    have e := l.2.2.1
    rw [(w.1.begins w.1.stem.top h).2.1] at e
    obtain ⟨i,_,v⟩ := e
    exact (Canonical.le_height B.H _).not_gt v
  have k : 0<tip B.A (sheet s) :=
    lt_of_le_of_ne (zero_bound B.A _) (fun e => z (.inl e.symm))
  have b := fun t => z (.inr t)
  exact w.change_last a (.inr ⟨c,(w.1.tone w.1.stem.top).zero.mp v,u,.inr ⟨b,b,k,l⟩⟩)

end Clear
#print axioms Clear.increase
#print axioms Clear.promote
#print axioms Clear.restart
end
end YNext.Inside.Language.Multi
