import YNext.GameIncoming

/-! At a cut after the moved point, the margin can be read
directly from the supplied board. -/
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


theorem low_edge (a : Lawful m g) (b : Lawful m f)
    (t : Step B.A (sheet s) k (sheet g) (sheet f)) (u : edge B.A (sheet f) j i)
    (l : i<φ B.A k (P B.A k)) : edge B.A (sheet g) j i := by
  refine a.stem.immediate ((t.low _ (u.lt.trans l)).on.mpr u.left) ((t.low _ l).on.mpr u.right)
    u.lt (fun x v e => ?_)
  exact b.stem.tight _ _ _ u ((t.low _ (e.trans l)).on.mp v) e

theorem low_margin (a : Lawful m g) (b : Lawful m f)
    (t : Step B.A (sheet s) k (sheet g) (sheet f)) (l : i<φ B.A k (P B.A k))
    (n : ¬start B.A (sheet g) i) (e : EarlierPair m g f i) :
    Margin f i (stamp m g i) := by
  intro j u
  have v := low_edge a b t u l
  rw [e _ v.left u.lt]
  refine ⟨(a.edge _ _ v).2 n,?_⟩
  intro z
  have c := (t.low _ (u.lt.trans l)).symm
  have w := (c.hot u.left).mp z
  have h := (a.route.link _ v.left w).dest a.route
  rw [c.rho u.left z,e _ h.1 (h.2.2.2.2.trans u.lt)]
  exact (a.link _ v.left w).child _ v

namespace Dropped
variable (b : Dropped m s d i) (t : Use m s k h f) (x : sheet h=sheet g)
include b t x

theorem same_move : Step B.A (sheet d) k (sheet g) (sheet f) := by
  rw [b.same,←x];exact t.step

theorem margin_moved (a : Lawful m s) (z : Lawful m g) (p : Offer m d k g)
    (v : EarlierPair m g h (φ B.A k i)) : Margin f (φ B.A k i) (stamp m d i) := by
  rcases le_or_gt (P B.A k) i with l|l
  · exact t.margin_high a l b.pair.adj.left b.pair.cont b.lower (b.last.zero b.lawful) (b.margin a)
  have r := p.2.1.low.point i b.last.adj.left l
  have u := p.1.strict b.last.adj.left p.1.cut l
  rw [←p.2.2 _ b.last.adj.left l]
  refine low_margin z t.legal (b.same_move t x) u (mt r.start.mp b.last.cont) ?_
  intro j n q
  have y : listed h j := by unfold listed;rw [x];exact n
  have c := q.trans u
  rw [t.low _ c ((t.step.low _ c).on.mp y),v j n q]

theorem next_pair (a : Lawful m s) (z : Lawful m g) (p : Offer m d k g)
    (v : EarlierPair m g h (φ B.A k i)) :
    ∃ l, Dropped m f l (φ B.A k i) ∧ stamp m l (φ B.A k i)=stamp m d i ∧
      stamp m l (tip B.A (sheet f))=stamp m d (tip B.A (sheet s)) := by
  have q := b.pair.image a t
  have y := b.margin_moved t x a z p v
  have e := b.last.follows b.lawful
  have o := b.last.one b.lawful
  rw [b.same] at e o
  exact reshape_pair t.legal q (by rw [t.old _ b.pair.adj.left];exact b.lower)
    y e (b.last.zero b.lawful) o

end Dropped
#print axioms Dropped.next_pair
end
end YNext.Inside.Language
