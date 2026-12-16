import YNext.Project

/-! The projection theorem for the actual game. It includes deleting
the obligation, lowering its destination, and changing the last marker
with a fixed numerical board when allowed. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}


theorem Cut.clear (c : Cut m s d) (a : Game T R) (w : Clear T R s) :
    Clear T R d := by
  refine clear_reflect (M:=fun d s => Cut m s d) ?_ c w (c.lawful w.1)
    (fun _ _ t => t.prune.raw) ?_
  · apply a.internal
    intros
    game_form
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
end
end YNext.Inside.Language
