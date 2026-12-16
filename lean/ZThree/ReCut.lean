import ZThree.RelayRange

/-! Data shared by a true projection and the stage immediately
before checking the changed pending graph. -/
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


structure ReCut (t : History.TrueArithmetic M) (d s : Obj D) : Prop where
  num : Prune (digits D t) (sheet d) (sheet s)
  pos : ∀ i, Arith.Moves.on (digits D t) (sheet s) i →
    i < tip (digits D t) (sheet s) → Lab.pos s i=Lab.pos d i
  maps : ∀ i, Arith.Moves.on (digits D t) (sheet s) i → i < tip (digits D t) (sheet s) →
    hot (digits D t) (sheet s) i → J s i=J d i
  last : CanChange t d (sheet s) (Lab.pos s (tip (digits D t) (sheet s)))

theorem Fold.recognized (a : Fold t d s) : ReCut t d s :=
  ⟨a.numeric,a.positions,a.relays,a.last⟩

namespace ReCut
variable (f : ReCut t d s)
include f

theorem shared : Shared t s d (tip A (sheet s)) :=
  ⟨f.num.common.agree.symm,fun _ l h => f.maps _ h l⟩

theorem center (i : M.N) :
    Arith.Moves.e A (sheet s) i=Arith.Moves.e A (sheet d) i := by
  unfold Arith.Moves.e
  rw [f.num.raw]
theorem pivot (i : M.N) :
    Arith.Moves.p A (sheet s) i=Arith.Moves.p A (sheet d) i := by
  unfold Arith.Moves.p
  rw [f.num.raw]

theorem old_hot (a : Arith.Moves.on A (sheet s) n) (h : hot A (sheet s) n) :
    hot A (sheet d) n := by
  rcases (f.num.bounds _ a).eq_or_lt with rfl|l
  · exact (f.num.tail.pending h).1
  exact ((f.num.common.before _ l).symm.hot a).mp h

theorem same_hot (a : Arith.Moves.on A (sheet s) n) (h : hot A (sheet s) n) :
    Lab.pos s n=Lab.pos d n := by
  rcases (f.num.bounds _ a).eq_or_lt with rfl|l
  · rcases f.last with w|w|w
    · exact w.2.2
    · exact (w.2.2.1 h).elim
    exact (w.2.2.2.1 h).elim
  exact f.pos _ a l

theorem advance (a : Arith.Moves.on A (sheet s) n) :
    Lab.pos d n=Lab.pos s n ∨ before (Lab.pos d n) (Lab.pos s n) := by
  rcases (f.num.bounds _ a).eq_or_lt with rfl|l
  · rcases f.last with w|w|w
    · exact .inl w.2.2.symm
    · exact .inr w.2.2.2
    exact w.2.2.2.2
  exact .inl (f.pos _ a l).symm

theorem below (a : Arith.Moves.on A (sheet d) m) (l : m < tip A (sheet s)) :
    Lab.pos s m=Lab.pos d m := f.pos _ (f.num.inside a l.le) l

theorem previous (a : Arith.Moves.on A (sheet s) n) (h : hot A (sheet s) n)
    (b : Board t d) :
    Lab.pos s (Arith.Moves.e A (sheet s) n)=Lab.pos d (Arith.Moves.e A (sheet d) n) ∧
    Lab.pos s (Arith.Moves.p A (sheet s) n)=Lab.pos d (Arith.Moves.p A (sheet d) n) := by
  have z := b.live.1.link _ (f.num.sub a) (f.old_hot a h)
  erw [f.center,f.pivot]
  exact ⟨f.below z.source.right (z.eLt.trans_le (f.num.bounds _ a)),
    f.below z.source.left (z.pLt.trans_le (f.num.bounds _ a))⟩

end ReCut
#print axioms ReCut.previous
end GapStudy.ThreeSort.Local.Obj.Lab
