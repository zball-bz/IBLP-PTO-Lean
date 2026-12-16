import Station.SeamTrack

/-! Direct horizontal and vertical rows on the copied portion of
the seam segment. Earlier vertical sources stay at their addresses. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Band (Face)
variable {m s t c i j n u v w x y d r : ℕ} {B E : Book} {k : Block} {f g F G : Fn}

theorem keep_face {l} (h : AtBlock k) (lo : k.P≤x) (hi : x<k.X.length)
    (p : Face (k.row x) f g l) (last : g l=x)
    (q : Track (out k) F (l+1))
    (e : ∀ i, i≤l+1 → F i=k.φ (f i)) (z : ∀ i, i≤l → G i=k.φ (g i)) :
    Face (line (out k) (k.φ x)) F G l := by
  have a : YNext.Tower.Stretch k plain f F (l+1) := ⟨q,e⟩
  have b : YNext.Tower.Aligned k plain g G l := by
    intro i h j b
    rw [plain_inc] at b
    rw [Nat.eq_zero_of_le_zero b,Nat.add_zero,Nat.add_zero]
    exact z _ h
  exact YNext.Tower.Frames.grow p h (h.complex lo hi p.large) a b last (Nat.zero_le _)

theorem TrackAt {X : Diagram} (p : Track X f n) (b : i+j≤n) :
    Track X (fun x => f (i+x)) j := by
  refine ⟨fun x h => ?_⟩
  exact p.edge _ (by omega : i+x<n)

theorem cell_plus (m i s : ℕ) : wall m i+(1+s)=cell m i s := (Nat.add_assoc ..).symm

namespace Seam
variable (a : Seam m B E u v c s n d F k)
local notation "M" => glued m B E u v c s n d F k
include a

theorem wall_point (j : ℕ) (z : x<Station.width m) :
    (M v).atN (wall m (F j)+x) = k.φ ((B u).atN (wall m j+x)) := by
  rw [←span_at m F j z,a.send]

theorem flat (p : Direct m B t u i u j f) (l : cell m c s≤cell m j t)
    (b : cell m j t≤n) : Direct m M t v (F i) v (F j) (jump (F i) (F j)) := by
  have q := p.wire.progress rfl
  have h := (p.wire.horiz rfl).2.1
  have e := a.between l p.wire.grade b
  have grow : Face (k.row ((B u).atN (cell m j t)))
      (fun x => (B u).atN (wall m i+x)) (fun x => (B u).atN (wall m j+x)) (1+t) := by
    rw [←a.src.actual ((by decide : 0<2).trans (cell_pos ..)) b]
    exact p.flat
  apply Direct.across (a.strict q) h
  rw [horizontal,a.address l p.wire.grade]
  apply keep_face a.src.block (a.src.high l b) (a.src.slot b) grow (congrArg _ (cell_plus ..))
  · apply TrackAt a.track
    rw [Nat.add_assoc,cell_plus]
    exact (increasing_cells (a.strict q) (Nat.succ_le_succ h)).le.trans e
  · intro x xx
    exact a.wall_point i (by unfold Station.width;omega)
  intro x xx
  exact a.wall_point j (by unfold Station.width;omega)

theorem up (p : Direct m B t w i u j f) (w0 : w<u)
    (l : cell m c s≤cell m j t) (b : cell m j t≤n) :
    vertical m M t w i v (F j) (F ∘ f) := by
  have q := (p.wire.vert w0).2.center p.wire.grade
  have y := p.up w0
  rw [vertical,a.address l p.wire.grade,a.prior_eq w0]
  have h : Face (k.row ((B u).atN (cell m j t))) (B w).atN
      ((B u).atN ∘ span m f) (cell m i t) := by
    rw [←a.src.actual ((by decide : 0<2).trans (cell_pos ..)) b]
    exact y
  have e : ((B u).atN ∘ span m f) (cell m i t)=(B u).atN (cell m j t) := by
    rw [Function.comp_apply,span_cell _ _ _ p.wire.grade,p.wire.last]
  apply keep_face a.src.block (a.src.high l b) (a.src.slot b) h e
  · have w := (a.src.path.before w0).path.track.slice q.le
    have b := a.src.earlier _ w0 _ q
    have g : k.A ≤ k.P := a.src.block.ctrl.minimum
    have l : k.P<k.X.length := a.src.block.room
    exact (w.trim (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).extend
      a.src.block.retained
  · intro x e
    exact (a.src.quiet w0 (e.trans_lt q)).symm
  intro x _
  rw [Function.comp_apply,span_comp,a.send]
  rfl

theorem raised (p : Direct m B t w i u j f) (w0 : w<u)
    (l : cell m c s≤cell m j t) (b : cell m j t≤n)
    (h : ∀ z, z < i → Through m M (m+1) w z v (F (f z)) (F ∘ f)) :
    Direct m M t w i v (F j) (F ∘ f) := by
  have y := w0.trans_le a.levels
  have e : Increasing i (F j) (F ∘ f) :=
    ⟨by rw [Function.comp_apply,p.wire.last],fun _ _ l z => a.strict (p.wire.inc.lt l z)⟩
  refine ⟨⟨p.wire.grade,e,y.le,fun u => (y.ne u).elim,fun _ => ⟨?_,?_⟩⟩,?_,fun _ => h⟩
  · rw [Function.comp_apply,p.wire.earlier w0,a.zero (Nat.zero_lt_of_lt w0)]
  · rw [Live,a.prior_eq w0]
    exact (p.wire.vert w0).2
  rw [Visible,if_neg y.ne]
  exact a.up p w0 l b

#print axioms raised
end Seam
end GapStudy.Station
