import ReplayBlock.Terminal

/-! The ordered filler list in each source interval is paired with
consecutive physical addresses on the target. The same statement
is needed at positions hidden in a coherent family. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m u v i j s t x n l : ℕ} {D : Layout m} {B : Book} {f : Fn}
  {a b : Warp}

def imageLine (m : ℕ) (a : Warp) (k : Block) (A : Page) (f : Fn) : Fn :=
  (scaled m a).restore (k.φ ∘ A.atN ∘ span m f)

theorem image_at {k : Block} {A : Page} (l : t≤(scaled m a).inc i) :
    imageLine m a k A f (span m a i+t) = k.φ (A.atN (span m f i))+t :=
  (scaled m a).read l

theorem image_aligned (m : ℕ) (a : Warp) (k : Block) (A : Page) (f : Fn) (n : ℕ) :
    YNext.Tower.Aligned k (scaled m a) (A.atN ∘ span m f) (imageLine m a k A f) n :=
  YNext.Tower.aligned_restore

namespace Higher
variable (h : Higher D B v)
local notation "K" => D.block
local notation "N" => (Page.stop (B v))
local notation "V" => D.cols B v
local notation "U" => D.cols B u
local notation "E" => D.dest B
local notation "Y" => out D.block
local notation "A" => E (D.level v)
local notation "L" => E (D.level u)
include h

theorem raw (p : Direct m B s u i v j f) (b : cell m j s≤N) (l : u<v)
    (t : x≤(scaled m U).inc (cell m i s)) :
    YNext.Band.Face (line Y (D.block.φ ((B v).atN (cell m j s))+x))
      (L).atN (imageLine m U K (B v) f) (span m U (cell m i s)+x) := by
  have q := p.up l
  unfold vertical at q
  rw [h.current ((by decide : 0<2).trans (cell_pos ..)) b] at q
  have e := h.here.block.complex (h.high b) (h.before b) q.large
  have g := (p.wire.vert l).2.center p.wire.grade
  have y := (h.through _ l).stretch le_rfl g
  have z : ((B v).atN ∘ span m f) (cell m i s)=(B v).atN (cell m j s) :=
    congrArg _ ((span_cell _ _ _ p.wire.grade).trans (congrArg (fun j => cell m j s) p.wire.last))
  exact YNext.Tower.Frames.grow q h.here.block e y (image_aligned m U K (B v) f _) z t

theorem corresponding (e : x<cell m i s) (b : cell m j s≤N)
    (p : Wire m B s u i v j f) (w : slack U f V i)
    (r : t≤(scaled m U).inc x) :
    ((A).atN ∘ span m (grow U V f)) (span m U x+t) =
      imageLine m U K (B v) f (span m U x+t) := by
  rw [Function.comp_apply,span_gap r,image_at r]
  exact h.group ((p.inc.cell_strict p.grade e).trans_le b)
    (r.trans (slack_scale w e p.grade))

theorem projected (p : Direct m B s u i v j f) (b : cell m j s≤N) (l : u<v)
    (w : slack U f V i) :
    vertical m E s (D.level u) ((U) i) (D.level v) ((V) j) (grow U V f) := by
  have t := h.raw p b l (Nat.zero_le _)
  rw [Nat.add_zero,Nat.add_zero,span_cell _ _ _ p.wire.grade] at t
  rw [vertical,h.slot_row p.wire.grade b]
  apply t.congr (fun _ _ => rfl)
  intro y e
  rw [←span_cell m (D.cols B u) i p.wire.grade] at e
  obtain ⟨x,d,q,t,rfl⟩ := (scaled m U).locate e
  exact h.corresponding q b p.wire w t

theorem middle (p : Direct m B (m+1) u i v j f) (b : wall m (j+1)≤N)
    (w : slack U f V i) (r : x ≤ reach m ((U).inc i)) :
    YNext.Band.Face ((A).row (peak m ((V) j)+x))
      (L).atN ((A).atN ∘ span m (grow U V f)) (peak m ((U) i)+x) := by
  have e : peak m j<N := by rwa [wall_peak] at b
  have l := p.wire.terminal rfl
  have v0 : x ≤ (scaled m U).inc (peak m i) := by rwa [peak_rate]
  have u0 : x ≤ (scaled m V).inc (peak m j) := by rw [peak_rate,←h.last_inc p b]; exact r
  have q := h.raw p e.le l v0
  change YNext.Band.Face (line Y (D.block.φ ((B v).atN (peak m j))+x))
    (L).atN _ (span m U (peak m i)+x) at q
  rw [span_peak] at q
  have t := h.group e u0
  rw [span_peak] at t
  have z := growth u0 e
  rw [scaled_peak] at z
  rw [h.row (by rw [h.here.stop _ le_rfl];exact z.le),t]
  apply q.congr (fun _ _ => rfl)
  intro y e'
  rw [←scaled_peak m U i] at e'
  rcases (scaled m U).locate_last e' with ⟨a,b',m0,k',rfl⟩|⟨a,m0,rfl⟩
  · exact h.corresponding m0 e.le p.wire w k'
  have u1 := m0.le.trans v0
  rw [Function.comp_apply,scaled_apply,span_gap u1,image_at u1,span_peak,p.wire.last]
  exact h.group e (m0.le.trans u0)

#print axioms middle
end Higher
end GapStudy.Station
