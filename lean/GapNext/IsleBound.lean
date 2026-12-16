import GapNext.IsleCenters

/-! Every finite diagram of isolated two-row exceptions, regardless of the distances of their owners, is strictly bounded below the first nonzero site. -/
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

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}

theorem bounded (h : Soft δ n D) : best n D < depth first := by
  obtain ⟨M,l,t⟩ := any_distance δ
  have v := t h
  exact (le v).trans_lt ((M.bounded v).trans l)

theorem unrestricted : ∃ M : Broad.Clock, M.limit=depth first ∧
    ∀ {n D}, Soft n n D → M.domain n D := by
  have change {n m D} (h : Soft n m D) : Soft m m D := by
    refine ⟨h.d,?_⟩
    intro z x p a
    have f := h.rule a
    have := a.last
    exact ⟨f.pos,by omega,f.hi,f.span,f.roof,f.sink,fun q => (Bool.false_ne_true q.1).elim⟩
  have choice {n D} (d : Soft n n D) : ∃ M : Broad.Clock, M.domain n D ∧ M.tick n D=best n D := by
    obtain ⟨_,_,b⟩ := any_distance n
    exact attains (b d)
  have read {n D E} (g : Soft n n D) (q : Agree n D E) : best n E≤best n D := by
    obtain ⟨M,h,t⟩ := choice g
    exact (le (M.transfer h q).1).trans_eq ((M.transfer h q).2.trans t)
  refine ⟨⟨fun n D => Soft n n D,best,depth first,bounded,?_,?_,?_,?_⟩,rfl,fun h => h⟩
  · exact fun h _ l => change (h.trim l)
  · intro n D h m l
    obtain ⟨M,r,e⟩ := choice h
    exact (le (M.trim r l.le)).trans_lt ((M.drops r l).trans_eq e)
  · intro n D E h l
    exact ⟨h.read l,le_antisymm (read h l) (read (h.read l) l.symm)⟩
  intro u D c k j h f m
  let z : Step (u+1) D u c k j false := ⟨⟨f,h.d⟩,h,m⟩
  obtain ⟨M,t,e⟩ := choice h
  have v := M.prepare t f m
  exact ⟨change z.next,(le v.1).trans (v.2.trans_eq e)⟩

open OneY OneY.Numeric Native
theorem rank {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (h : Soft δ t.val.values.length D) : rho t < depth first := by
  obtain ⟨M,l,p⟩ := any_distance δ
  have s := p h
  exact (M.native sh rd s).trans_lt ((M.bounded s).trans l)

#print axioms rank
#print axioms unrestricted
end Isle
end Twin
end GapStudy.GapNext.Leaf
