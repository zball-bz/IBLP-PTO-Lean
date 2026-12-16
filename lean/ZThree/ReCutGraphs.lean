import ZThree.ReCut

/-! At a changed hot exit, all smaller edges are unchanged.
It is enough to preserve the output range of the old composite
to the new destination. The same entire composite then remains.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

def SafeTail (t : History.TrueArithmetic M) (d : Obj D) (s : M.N) (g : Obj D) :=
  let B := digits D t
  let i := tip B s
  hot B s i →
    Segment (Lab.pos d (Arith.Moves.e B (sheet d) i)) g ∧ Sub g (J d i) ∧
      Outputs (rayAt d (rho B s i) i) g

theorem keep_tail_graph (p : Paint t v d) {s : M.N} (a : Prune A (sheet d) s) :
    SafeTail t d s (J d (tip A s)) := by
  intro h
  have z := a.tail.pending h
  exact ⟨(p.relay _ a.endAt z.1).toSegment,.refl _,p.base.outputs z.2⟩

namespace ReCut
variable (f : ReCut t d s)
include f

theorem old_ray (p : Board t d) (a : Arith.Moves.on A (sheet s) n)
    (z : hot A (sheet s) n) :
    Ray A (sheet d) (rho A (sheet s) n) (rho A (sheet s) n) n := by
  rcases (f.num.bounds _ a).eq_or_lt with rfl|l
  · exact (f.num.tail.pending z).2
  erw [(f.num.common.before _ l).symm.rho a z]
  exact (p.live.1.link _ (f.num.sub a) (f.old_hot a z)).stack

theorem safety (e : SafeTail t d (sheet s) (J s (tip A (sheet s))))
    (p : Paint t v d) (a : Arith.Moves.on A (sheet s) n) (z : hot A (sheet s) n) :
    Segment (Lab.pos d (Arith.Moves.e A (sheet d) n)) (J s n) ∧ Sub (J s n) (J d n) ∧
      Outputs (rayAt d (rho A (sheet s) n) n) (J s n) := by
  rcases (f.num.bounds _ a).eq_or_lt with rfl|l
  · exact e z
  erw [f.maps n a l z]
  exact ⟨(p.relay _ (f.num.sub a) (f.old_hot a z)).toSegment,.refl _,
    p.base.outputs (f.old_ray p.base a z)⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem preserve_ray (H : Gauge W K P G) (p : Paint t v d) (q : Board t s)
    (w : W.has d) (h : W.has s)
    (e : SafeTail t d (sheet s) (J s (tip A (sheet s))))
    (a : Arith.Moves.on A (sheet s) n) (z : hot A (sheet s) n) :
    rayAt s (rho A (sheet s) n) n=rayAt d (rho A (sheet s) n) n := by
  have g := q.live.1.link n a z
  have r := f.old_ray p.base a z
  obtain ⟨j,b,c⟩ := f.safety e p a z
  have l := p.relay _ (f.num.sub a) (f.old_hot a z)
  by_cases k : Arith.Moves.e A (sheet s) n=rho A (sheet s) n
  · have i := (f.center n).symm.trans k
    erw [p.base.one_ray r i] at c ⊢
    erw [q.one_ray g.stack k]
    exact c.exact l.toSegment j.bare b
  obtain ⟨_,m⟩ := ((Ray.cases g.stack q.live.1).resolve_left k)
  have v := f.shared.ray q p.base H h w m (g.pLt.trans_le (f.num.bounds _ a))
  have t := f.pivot n
  have z' := p.base.long_ray r (fun u => k ((f.center n).trans u))
  erw [z'] at c ⊢
  erw [q.long_ray g.stack k,v,t]
  exact c.composite l.toSegment b

end ReCut
#print axioms ReCut.preserve_ray
end GapStudy.ThreeSort.Local.Obj.Lab
