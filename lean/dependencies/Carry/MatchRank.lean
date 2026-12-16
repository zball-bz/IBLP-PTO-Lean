import Carry.PowerView
import Weak.Join
import Weak.NextDigit

/-! Consequences of the geometric comparison hypotheses at the
specific iBLP addresses. These hypotheses remain explicit. -/
namespace IBLP.Shift.BareCuts
open WF030 Ordinal IBLP.Shift.Bands
open OneY.PairPTO (seedRank roundRank rho alpha)
open OneY.PairPTO.Window (ceiling)
open OneY.PairPTO.Window.Relax
open OmegaY.PTO.Gap.Thin
open OneY.Numeric (GeneratedExpr)
variable {r m : ℕ} {a : Ordinal.{0}}

/-- Two paper inputs. The subscript r counts moving bands,
so the iBLP term is P_(r+1) in the text. -/
structure Geometry (r : ℕ) : Prop where
  read : ∀ m, roundRank (Nat.succ_pos r) m ≤ R (X r)
  bound : R (X r) ≤ ceiling r

theorem Geometry.eq (g : Geometry r) : R (X r)=seedRank (r+2) :=
  le_antisymm (g.bound.trans_eq (complete r))
    ((OneY.PairPTO.rounds_lub (Nat.succ_pos r)).2 (by rintro _ ⟨m,rfl⟩;exact g.read m))

theorem Geometry.all (g : Geometry r) :
    R (X r)=Bare.pto (Bare.minus (r+1)) ∧
    R (X r)=Bare.pto (Bare.plus (r+1)) ∧
    R (X r)=rho (OneY.PairPTO.seedWord (r+2)) ∧
    (OneY.PairPTO.seedWord (r+2)).val.values=[1,r+3] := by
  obtain ⟨p,q⟩ := Bare.integer_points (Nat.succ_pos r)
  exact ⟨g.eq.trans p.symm,g.eq.trans q.symm,g.eq,rfl⟩

theorem fromLimit_two (g : Geometry 1) :
    R (fromLimit 0 [2,2])=Bare.pto (Bare.plus 2) ∧
     R (fromLimit 0 [2,2])=rho (OneY.PairPTO.seedWord 3) ∧
     (OneY.PairPTO.seedWord 3).val.values=[1,4] := by
  rw [Weak.Window.concrete.1]
  exact g.all.2

theorem alphabet (h : ∀ j, Geometry (j+1)) : R IBLP.B=alpha := by
  rw [expand_lim (sound030.ofPath Path.belowB) (by decide)]
  simp_rw [Weak.sparse,fun n => (h n).eq]
  exact (OneY.PairPTO.alpha_lub 3).csSup_eq (Set.range_nonempty _)

theorem interior (g : Geometry r) (u : Geometry (r+1))
    (b : R (Weak.joint r)<a) (l : a<R (X (r+1))) :
    (∃! Y, Path IBLP.D Y ∧ R Y=a ∧ Weak.joint r <+: Y ∧ (r+1)*(r+2)+3<Y.length) ∧
    (∃ t : GeneratedExpr, rho t=a ∧ ∃ x w, t.val.values=1::(r+3)::x::w) ∧
    ∃! H, fixed (r+1) (H+2) ≤ a ∧ a < fixed (r+1) (H+3) := by
  have d : R (X (r+1))<R IBLP.B := by
    rw [←Weak.sparse]
    exact step_lt (sound030.ofPath Path.belowB) ⟨by decide,_,rfl⟩
  have low : seedRank (r+2)<a := g.eq.symm.trans_lt ((Weak.rises_one _).1.trans b)
  have high : a<seedRank (r+3) := l.trans_eq u.eq
  obtain ⟨t,e,_⟩ := OneY.PairPTO.below_rho high
  exact ⟨Weak.join_pin r a b (l.trans d),⟨t,e,
    PowerView.first_two (low.trans_eq e.symm) (e.trans_lt high)⟩,PowerView.locate low.le high⟩

#print axioms Geometry.all
#print axioms fromLimit_two
#print axioms alphabet
#print axioms interior
end IBLP.Shift.BareCuts
