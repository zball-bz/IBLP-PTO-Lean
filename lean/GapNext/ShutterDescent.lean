import GapNext.ShutterArms

/-! The condition survives every genuine step, including an arbitrary finite preparation count, and every actual predecessor of the eleven-letter prefix satisfies it. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Shutter
open Latch

theorem Dry.read (g : Dry n D) (l : Agree n D E) : Dry n E := by
  refine ⟨l.core g.toCore,?_,?_⟩
  · intro p x y a b v r q
    rw [←l (by decide) a.le (b.trans v)]
    exact g.gate a b v (r.trans_eq (l (by decide) (a.trans b).le v).symm)
      (q.trans_eq (l (by decide) b.le v).symm)
  intro z x p e
  obtain ⟨a,b,r,s⟩ := g.dry (e.read l.symm)
  refine ⟨(l (by decide) le_rfl (e.left.trans_lt e.second.last)).symm.trans a,b,r,s.lt,?_,?_⟩
  · intro y q v
    exact (l (by decide) (s.lt.le.trans q) v).symm.trans (s.roof q v)
  intro i y u h q v t
  rw [←l (by decide) (h.le.trans q) v] at t ⊢
  rw [←l (by decide) le_rfl v]
  exact s.stop u h q v t

theorem Dry.steps (e : Events k j u D m E) (b : Bottom D u k j) (h : Dry (u+1) D) :
    Bottom E m k j ∧ Dry (m+1) E := by
  induction e with
  | stop => exact ⟨b,h⟩
  | step _ f ih =>
    exact ⟨ih.1.next f,Action.next ⟨⟨f,ih.2.toCore⟩,ih.2,ih.1⟩⟩

open OneY OneY.Numeric Native
variable {v t : ZeroY.Expr}

theorem Dry.next (h : Dry t.values.length (scores (word t)))
    (e : Numeric.Step v t) (f : Shallow 2 t) : Dry v.values.length (scores (word v)) ∧ Shallow 2 v := by
  have q := List.length_pos_iff.mpr (step_iff_nonempty.mp e).1
  let u := t.values.length-1
  have l : t.values.length=u+1 := by unfold u;omega
  obtain ⟨k,j,E,b,g,r,s⟩ := Latch.native f (D:=scores (word t)) (fun _ _ _ => rfl) l e
  rw [l] at h
  exact ⟨(((h.steps g b).2).trim (Nat.le_succ _)).read r,s⟩

theorem segment (l : StrictDescent v Eleven.P) : Dry v.values.length (scores (word v)) ∧ Shallow 2 v := by
  cases l with
  | single e =>
    obtain ⟨⟨n,rfl⟩,_⟩ := e
    exact ⟨Eleven.family n,Eleven.shallow.expand n⟩
  | tail a b =>
    obtain ⟨⟨n,rfl⟩,_⟩ := b
    have q : ∀ {u : ZeroY.Expr}, StrictDescent v u →
        Dry u.values.length (scores (word u)) → Shallow 2 u →
        Dry v.values.length (scores (word v)) ∧ Shallow 2 v := by
      intro u p
      induction p with
      | single p => exact fun h f => h.next p f
      | tail _ p ih => exact fun h f => ih (h.next p f).1 (h.next p f).2
    exact q a (Eleven.family n) (Eleven.shallow.expand n)

theorem before {w : GeneratedExpr} (l : rho w<rho (headAt 11)) :
    Dry w.val.values.length (scores (word w.val)) :=
  (segment ((generated_exprLt_iff OneYTruth.WellOrdering.expansion_wellFounded _ _).mp
    ((typein_lt_typein GeneratedLt).mp l))).1

#print axioms before
end Shutter
end Twin
end GapStudy.GapNext.Leaf
