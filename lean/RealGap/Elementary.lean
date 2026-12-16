/-
The comparison on a separated set of bad nodes uses the strategy of
OneYTruth/Gap/TruthUnique.lean in Phyrion1343/WO-PTO-Lean,
b4dc2463930f30eea58652e6055ad94e9380e1be. Apache-2.0, see
../LICENSE-WO-PTO-Lean. The tables here have different structures
and domains. Existential witnesses are reflected to a smaller level.
-/
import RealGap.Tarski

/-! Internal formula codes in the smaller level are preserved for all
internal finite assignments over it. This includes formulas of
externally nonstandard depth. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Parse Truth Levels.History
variable {B D T v w n : U}

namespace Match
variable (M : Match H d t B D T)
include M

theorem eval_iff (g : Good V b f) (m : Mem V v D) (fp : Mem V f B)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V D t T u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V D t T u) :
    Eval V H.carrier d t f v n ↔ Eval V B D T f v n := by
  refine exists_congr fun q => ?_
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ (or_congr ?_ ?_)))
  · refine and_congr_right fun e => ?_
    have y : Child V b n q := g.args H e
    exact not_congr (four _ y.1 (e.down (i:=0) rfl) v m)
  · refine and_congr_right fun e => ?_
    have y : Fork V b n q := g.args H e
    obtain ⟨i,j,u,l,r⟩ := y
    have left := six i l.1 (e.down (i:=2) (Parse.Descent.below (k:=0) u (.inl rfl) rfl)) v m
    have right := six j r.1 (e.down (i:=2) (Parse.Descent.below (k:=0) u (.inr rfl) rfl)) v m
    refine exists_congr fun i' => exists_congr fun j' => and_congr_right fun q' => ?_
    obtain ⟨rfl,rfl⟩ := u.injective q'
    exact and_congr left right
  refine and_congr_right fun e => ?_
  have y : Quant V b n q := g.args H e
  obtain ⟨_,_,p,_⟩ := y
  have path := e.down (i:=0) rfl
  exact M.value_iff (below_path M.tr fp path) m (four _ p path)

theorem climb (g : Good V b f) (fp : Mem V f B)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V D t T u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V D t T u) :
    Agree V D t T f := by
  intro v m
  constructor
  · intro e
    obtain ⟨n,h,a,b⟩ := M.big.admits e
    exact (M.small.2.2 _ _ _ ⟨m,a,b⟩).mpr ((M.eval_iff g m fp four six).mp
      ((M.big.2.2 _ _ n ⟨h,a,b⟩).mp e))
  intro e
  obtain ⟨n,h,a,b⟩ := M.small.admits e
  exact (M.big.2.2 _ _ _ ⟨M.push m,a,b⟩).mpr ((M.eval_iff g m fp four six).mpr
    ((M.small.2.2 _ _ n ⟨h,a,b⟩).mp e))

theorem agreement (p : Parse.Well V f n) (fp : Mem V f B) : Agree V D t T f := by
  obtain ⟨_,b,m,g⟩ := p
  obtain ⟨bad,sep⟩ := Truth.separate_bad H b D t T
  obtain ⟨hit,rule⟩ := Window.cut_set H
    (BoundedDef.Def.mem PacketTower.ident (.const B)) bad
  by_contra no
  apply Parse.Descent.no_descent H hit ⟨f,(rule _).mpr ⟨(sep _).mpr ⟨m,no⟩,fp⟩⟩
  intro x a
  obtain ⟨l,q⟩ := (rule _).mp a
  obtain ⟨j,e⟩ := (sep _).mp l
  by_contra fail
  apply e
  refine M.climb (g x j) q ?_ ?_
  · intro u h path
    by_contra n
    exact fail (.inl ⟨u,(rule _).mpr ⟨(sep _).mpr ⟨h,n⟩,below_path M.tr q path⟩,path⟩)
  intro u h path
  by_contra n
  exact fail (.inr ⟨u,(rule _).mpr ⟨(sep _).mpr ⟨h,n⟩,below_path M.tr q path⟩,path⟩)

theorem legal (h : Levels.Legal V (tests V) H.carrier d f v) (m : Mem V v B) :
    Levels.Legal V (tests V) B D f v :=
  ⟨Skolem.tuple_back M.big.1 M.small.1 M.tr h.1 m,h.2⟩

/-- A subset defined at the head, when supported in the smaller
structure, has the same definition there. -/
theorem restrict (h : Levels.Legal V (tests V) H.carrier d f v)
    (q : Levels.Defines V (tests V) H.carrier d t f v x)
    (fp : Mem V f B) (m : Mem V v B) (l : PacketTower.Below V x B) :
    Levels.Defines V (tests V) B D T f v x := by
  have w := M.legal h m
  obtain ⟨_,_,_,_,z⟩ := h.2
  have eq := M.agreement z fp
  intro y
  constructor
  · intro p
    obtain ⟨_,u,_,a,e⟩ := (q y).mp p
    have s := (M.small.1.1 u).mpr (append_to H ((M.small.1.1 v).mp w.1) (l y p) a)
    exact ⟨l y p,u,s,a,(eq u s).mp e⟩
  rintro ⟨p,u,r,a,e⟩
  exact (q y).mpr ⟨M.sub _ p,u,M.push r,a,(eq u r).mpr e⟩

end Match
#print axioms Match.agreement
#print axioms Match.restrict
end GapStudy.RealGap
