import ReplayBlock.Opening

/-! The two ways of opening a saved branch share a literal final
block. Its physical index may exceed the intended receiving cell. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m s t u v i j x y n : ℕ} {p w : Position m} {Y : Diagram} {r : Line} {F : Warp}

structure Start (w : Position m) (s u i j : ℕ) (F : Warp) : Prop where
  pos : 0 < i
  small : s≤m
  level : u≤w.u
  last : F i=j
  tail : ∀ x, i≤x → F x=x+(j-i)
  full : cell m j s≤top m (w.c w.n)
  shape : s=0 ∨ w.c 0≤j
  low : ∀ ⦃t v x y f⦄, Direct m w.B t v x u y f → cell m y t < cell m i s →
    Sent m w.B u w.u F t v x y f

namespace Start
variable (a : Start w s u i j F)

def layout (a : Start w s u i j F) (Y : Diagram) (r : Line) : Layout m :=
  ⟨blk Y r 0,w.B,u,w.u-u,i,s,j-i,F,a.pos,a.small,a.tail⟩

include a
theorem land : (a.layout Y r).land=w.u := Nat.add_sub_of_le a.level
theorem src : (a.layout Y r).src=key m w.B u i := rfl
theorem tgt : (a.layout Y r).tgt=key m w.B w.u j := by
  rw [Layout.tgt,a.land,show (a.layout Y r).atCol=F i from rfl,a.last]
  rfl

theorem behind {z : Mark m} (Y : Diagram) (r : Line) :
    (a.layout Y r).behind z=if z.level<u then z else key m w.B w.u (F z.column) := by
  rw [Layout.behind,a.land];rfl

theorem trigger (e : Ends w.X n Y r) (p : 0<r.pivot) (g : w.first≤n)
    (l : (w.B w.u).atN (cell m j s) ≤ n)
    (cut : r.pivot=(w.B u).atN (cell m i s))
    (min : (w.B u).atN 0 ≤ r.minPt)
    (b : ∀ x, x<cell m i s → (w.B w.u).atN (span m F x)=Shift.move Y r ((w.B u).atN x)) :
    Trigger w (a.layout Y r) := by
  have h := w.path
  have z : w.first-1<n := (Nat.sub_lt w.ne (by decide : 0<1)).trans_le g
  have ht : ∀ x, x<cell m i s →
      (w.B w.u).atN (span m F x)=(blk Y r 0).φ ((w.B u).atN x) := by
    intro x d
    have q : span m F x<cell m j s := by
      have t := span_strict (m:=m) F.strict d
      rwa [span_cell _ _ _ (a.small.trans (Nat.le_succ _)),a.last] at t
    rw [blk_top _,←b _ d]
    rw [←b _ d,e.index]
    exact (h.track.le q.le a.full).trans l
  refine ⟨e.stage p 0,e.strict p 0,?_,e.kept_out p 0 z,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change w.first≤(blk Y r 0).X.length
    rwa [blk_len,e.index]
  · exact (e.kept z).trans (SameRows.of_prefix (List.prefix_append _ _) (e.kept z).2.1)
  · exact (e.stage p 0).startSite.ge
  · change w.first≤(blk Y r 0).φ ((w.B u).atN (cell m i 0))
    rcases Nat.eq_zero_or_pos s with rfl|b
    · rw [←cut,e.root p];exact g
    rw [←ht _ (by unfold cell;omega),span_cell _ _ _ (Nat.zero_le _),a.last]
    exact h.track.le (cell_mono (a.shape.resolve_left b.ne') le_rfl)
      ((cell_mono le_rfl (Nat.zero_le _)).trans a.full)
  · exact (blk_piv ..).trans cut
  · intro v l x d
    have k := ((h.drop a.level).old_lt l d).trans_le min
    have t : (blk Y r 0).A=r.minPt := by rw [Block.A,Block.C];unfold blk;rw [lastLine]
    exact k.trans_eq t.symm
  · rw [a.land,show (a.layout Y r).atCol=F i from rfl,a.last]
    have q : wall m j+s<cell m j s := by unfold cell;omega
    exact h.rim (q.le.trans a.full) (e.kept_out p 0 ((h.track.strict q a.full).trans_le l))
  · rw [a.land];exact ht
  intro t v x y f d z
  rw [a.land]
  exact a.low d z

#print axioms trigger
end Start
end GapStudy.Station
