import GapNext.PhaseMinimum
import GapNext.WQuotient

/-! Independently chosen diagrams on two windows agree on all common times.
The earlier oracle is compared only after taking the least disagreement. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

open NameEval NameEval.Schedule NameEval.Schedule.Clips
open BoundedDef Uniform
open OldDef (At Obj)
variable {B : OldDef.Base} {b c : Limit B.H} {R T : Schedule.History 0 B}
    (h : Solution b R) (u : Solution c T)

include h u
theorem agreement {p : At 0 B} (a : Live B.H b (ofLex p).1)
    (d : Live B.H c (ofLex p).1) (z : Obj B) : R p z ↔ T p z := by
  letI := numOrder B.H
  let bad := fun p : At 0 B => Live B.H b (ofLex p).1 ∧ Live B.H c (ofLex p).1 ∧
    ∃ z, ¬(R p z ↔ T p z)
  have r : ∀ {Y : Type} {Γ : Set (Y → B.U)} (i : Y → At 0 B), TermPhase B.H Γ i →
      Def B.V Γ (fun y => bad (i y)) := by
    intro Y Γ i v
    let old := fun x : Old B.V => x.val
    have w (A : Schedule.History 0 B) (e : ReadsPhase B.H (X:=Unit) ∅ (fun _ => A)) :
        Def B.V (up Γ old) (fun x => A (i x.1) x.2) :=
      e (fun _ => ()) (fun _ t => False.elim t) (z:=Prod.snd) (v.fst old) (Term.snd _ _)
    exact (readable B.H b 0 _ v.lead v.ords).and
      ((readable B.H c 0 _ v.lead v.ords).and
        (((w R h.read).iff (w T u.read)).neg.ex (olds B.H)))
  by_contra k
  obtain ⟨i,⟨l,m,y,v⟩,s⟩ := minimum_phase (R:=bad) r ⟨p,a,d,z,k⟩
  apply v
  rcases Clips.covered (B:=B) l with ⟨x,t⟩|g
  · have e := (Schedule.Blocks.first_iff (ofLex i).1).mpr ⟨x,t⟩
    exact (h.old _ _ e).trans (u.old _ _ e).symm
  have gc := (Clips.covered (B:=B) m).resolve_left (Clips.later g)
  rw [h.rows _ _ g,u.rows _ _ gc]
  suffices e : prev R i = prev T i by rw [e]
  funext j z
  refine propext (and_congr_right fun t => ?_)
  have p : (ofLex j).1 ≤ (ofLex i).1 :=
    (Prod.Lex.lt_iff.mp t).elim le_of_lt (fun u => u.1.le)
  exact not_not.mp fun no => s j t ⟨l.down p,m.down p,z,no⟩

theorem same_name {s t : Symbol B.H 0} (sb : Live B.H b s.1) (tb : Live B.H b t.1)
    (sc : Live B.H c s.1) (tc : Live B.H c t.1) : same R s t ↔ same T s t :=
  agreement h u (p:=time (max s.1 t.1) (Schedule.two B) (zNum B.H)) (sb.max tb) (sc.max tc) _

theorem same_child {s t : Symbol B.H 0} (tb : Live B.H b t.1)
    (tc : Live B.H c t.1) : Schedule.child R s t ↔ Schedule.child T s t :=
  agreement h u (p:=time t.1 (Schedule.one B) (zNum B.H)) tb tc _

#print axioms agreement
#print axioms same_name
#print axioms same_child
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

