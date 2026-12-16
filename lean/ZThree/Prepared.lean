import ZThree.Truncate
import ZThree.Transfer

/-! The working universe for the remaining argument. We take
the whole first uncountable *stage* as the common index set, so
pairing and closure under sequences need no separate identification
of a bijection between the cardinal and its stage.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {a b g x : Obj D} {r : ℕ} {S T K : Space D}

theorem Prepared.stage (h : Prepared W (r+1) K) (p : W.has (ordinal S)) :
    Covers W (level K) (level S) := h.cover _ (Scope.lower_level p)

theorem Working.map_below (h : Working W (r+1) (ordinal K))
    (p : W.has g) (q : MapOn a b g) (s : Inside K a) (v : Sub b (level K)) :
    Inside K g := by
  have u := Scope.down (Scope.lower_level h.first.1) ((mem_level _ _).mpr s)
  have m := (h.countable_below s).trans (q.cover u p) h.numbers.omega u p
  exact h.closed p (q.1.inside h.is_limit (fun _ d => (mem_level _ _).mpr (s.down d)) v) m

theorem Working.sequence_below (h : Working W (r+1) (ordinal K))
    (p : W.has g) (q : MapOn (omegaObj D) b g) (v : Sub b (level K)) :
    Inside K g :=
  h.map_below p q ((mem_ordinal _ _).mp h.omega_lt).1 v

def Sequences (W : Scope D) (K : Space D) (b u : Obj D) :=
  W.has u ∧ ∀ g, mem g u ↔ W.has g ∧ ∃ x, mem x (ordinal K) ∧ MapOn x b g

theorem Working.short_lists (h : Working W (r+1) (ordinal K))
    (u : W.has b) (v : Sub b (level K)) : ∃ p, Sequences W K b p ∧ Sub p (level K) := by
  have t := Scope.lower_level h.first.1
  have l : Predicate W (fun g => ∃ x, mem x (ordinal K) ∧ MapOn x b g) := by
    intro X τ g k
    refine exMember (Mark.const h.first.1) ?_
    intro Y υ π m x p
    exact (map_plain p (Mark.const u) (m.mark k)).fast
  obtain ⟨p,q,e⟩ := l.sep t
  refine ⟨p,⟨q,fun g => (e _).trans ?_⟩,fun _ m => ((e _).mp m).1⟩
  exact ⟨fun ⟨a,r⟩ => ⟨Scope.down t a,r⟩,fun ⟨a,x,b,d⟩ =>
    ⟨(mem_level _ _).mpr (h.map_below a d ((mem_ordinal _ _).mp b).1 v),x,b,d⟩⟩

noncomputable def bits (D : Basis M) [OrderedBasis D] :=
  dbl (natObj D D.B.zero) (natObj D D.B.one)

theorem two_values (h : Working W (r+1) (ordinal K)) :
    W.has (bits D) ∧ Sub (bits D) (level K) := by
  have a := ((mem_ordinal _ _).mp h.omega_lt).1
  have p := in_double h.is_limit (a.down (nat_mem _ D.B.zero)) (a.down (nat_mem _ D.B.one))
  exact ⟨Scope.down (Scope.lower_level h.first.1) ((mem_level _ _).mpr p),
    fun _ m => (mem_level _ _).mpr (p.down m)⟩

theorem Working.conditions (h : Working W (r+1) (ordinal K)) :
    ∃ p, Sequences W K (bits D) p ∧ Sub p (level K) :=
  h.short_lists (two_values h).1 (two_values h).2

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local
open IBLP
variable {M : Model} {r : ℕ} {X : Diagram}

theorem prepared_arithmetic
    (A : OmegaY.PTO.Gap.SetTree.Arithmetic M.pred (Arithmetic.Reals M))
    (t : LevelCA M (r+1)) :
    ∃ D : Basis M, ∃ _ : OrderedBasis D, D.B.ar=A ∧
      ∃ W K, Obj.Prepared W (r+1) (D:=D) K := by
  obtain ⟨D,h,e,W,u,q⟩ := same_arithmetic A t
  obtain ⟨K,rfl⟩ := Obj.all_ordinals q.first.2.1
  obtain ⟨V,k⟩ := q.prepare t
  exact ⟨D,h,e,V,K,k⟩

theorem semantic_of_prepared
    (h : ∀ {M : Model}, History.TrueArithmetic M →
      ∀ D : Basis M, ∀ [OrderedBasis D], ∀ W K, Obj.Prepared W (r+1) K →
        Obj.Certified (D:=D) W X) :
    History.Semantic (r+1) X := by
  intro M _ t p A
  obtain ⟨D,l,e,W,K,k⟩ := prepared_arithmetic A t
  rw [←e]
  exact (h p D W K k).terminates k.schemas

#print axioms prepared_arithmetic
#print axioms Obj.Working.conditions
#print axioms semantic_of_prepared
end GapStudy.ThreeSort.Local
