import YNext.GameReceipt

/-! Reuse an answer on the old prefix. An extension may add a
whole visible family. Only the new family requires any new checks. -/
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

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}


structure Resumes (s d : B.O) (U : Moment B (m+1)) : Prop where
  same : Agrees B.A (sheet s) (sheet d) (nxt B.A (sheet s))
  marks : Carries m s d
  head : stamp m d (nxt B.A (sheet s))=U

theorem Added.resumes (a : Added s d U) : Resumes s d U :=
  ⟨a.step.early,a.keep,a.placed⟩

def FreshFill (m : ℕ) (s d : B.O) (k : B.N) (l : B.O) :=
  hot B.A (sheet d) (nxt B.A (sheet s)) →
    ∀ j, 0<j → j≤width B.A k (sheet d) (sheet l) (nxt B.A (sheet s)) →
      Mirrors (stamp m d (nxt B.A (sheet s)))
        (stamp m l (part B.A k (sheet d) (sheet l) (rho B.A (sheet d) (nxt B.A (sheet s))) j))
        (stamp m l (φ B.A k (nxt B.A (sheet s))+j))

namespace Got
variable (a : Got T R s k g f) (v : Added s d U) (z : Resumes f l U)
include a z

theorem under_root : Copies m k g l := by
  intro i e h
  have r := (z.same.before i (e.trans_le a.receipt.boundary)).on.mpr h
  exact (z.marks _ r).trans (a.copied _ e r)

include v
theorem moved_all : Moved m d k l := by
  intro i p
  rcases v.step.marked _ p with w|rfl
  · rw [z.marks _ (a.receipt.icon w).marked,a.moved _ w,v.keep _ w]
  rw [←a.receipt.endLine,z.head,v.placed]

theorem fill (y : Lawful m l) (n : FreshFill m s d k l) : Fill m d k l := by
  intro i p b t j h w
  rcases v.step.marked _ p with u|rfl
  · have r := a.receipt
    have e := r.src.1.stem.below u
    have c := a.old (b.trans_lt e)
    have o := v.step.node r.src.1.stem u
    have t' := (o.hot u).mpr t
    have g' := (r.src.1.link _ u t').dest r.src.1
    have x := r.change v.step.early z.same y.stem g'.1 g'.2.1
    have q : part B.A k (sheet d) (sheet l) (rho B.A (sheet d) i) j=
        part B.A k (sheet s) (sheet f) (rho B.A (sheet s) i) j := by
      rw [←o.rho u t',Arith.Moves.part,Arith.Moves.part,x,
        v.step.early.q g'.2.1 (r.src.1.stem.below g'.1)]
    rw [r.length v.step.early z.same y.stem u] at w
    have d' := c.reply.track.present u b w
    have h₀ : listed f (part B.A k (sheet s) (sheet f) (rho B.A (sheet s) i) j) :=
      (r.arc g'.1 g'.2.1).marked ((w.trans_eq (width_hot t')).trans (add_right_more _ _ _))
    rw [q,v.keep _ u,z.marks _ h₀,z.marks _ d']
    exact c.put i u b t' j h w
  exact n t j h w

theorem answer (y : Lawful m l) (n : FreshFill m s d k l)
    (t : Step B.A (sheet d) k (sheet g) (sheet l)) : Use m d k g l :=
  ⟨t,y,a.under_root z,a.moved_all v z,a.fill v z y n⟩

omit z in
theorem silent (b : Added f l U) (u : ¬hot B.A (sheet d) (nxt B.A (sheet s)))
    (t : Step B.A (sheet d) k (sheet g) (sheet l)) : Use m d k g l :=
  a.answer v b.resumes b.legal (fun h => (u h).elim) t

end Got

#print axioms Got.answer
#print axioms Got.silent
end
end YNext.Inside.Language
