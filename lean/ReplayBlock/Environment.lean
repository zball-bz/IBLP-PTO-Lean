import ReplayBlock.Mapping

/-! A copied path up to a specified segment. The last-cell
condition is stronger than mere preservation of the old arrows.
It also supplies every inserted restriction. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Tower (Warp)
variable {m i j n s u v x y z l : ℕ} {B E : Book} {D : Layout m} {f : Fn}

structure Mounted (D : Layout m) (B : Book) (l : ℕ) : Prop where
  active : D.base ≤ l
  path : Trail m B D.block.X l (B l).stop
  room : (B l).atN (B l).stop < D.block.X.length
  wide : top m D.col ≤ (B D.base).stop
  seam : Seam m B D.caller D.base D.land D.col D.grade (B D.base).stop
    D.delay D.reindex D.block

namespace Mounted
variable (a : Mounted D B l)
include a

theorem block : AtBlock D.block := a.seam.src.block

theorem stage (b : u ≤ l) : Trail m B D.block.X u (B u).stop := by
  have r := a.path.drop b
  rcases b.eq_or_lt with rfl|e
  · exact a.path
  rwa [endAt,if_neg e.ne] at r

theorem below (b : u ≤ l) (t : i ≤ (B u).stop) :
    (B u).atN i < D.block.X.length := by
  refine (a.path.belowOld b ?_).trans_lt a.room
  rcases b.eq_or_lt with rfl|e
  · rwa [endAt,if_pos rfl]
  rwa [endAt,if_neg e.ne]

theorem drop (b : D.base≤u) (c : u≤l) : Mounted D B u :=
  ⟨b,a.stage c,a.below c le_rfl,a.wide,a.seam⟩

theorem height (h : D.base<v) (b : v≤l) (i : ℕ) (e : i≤(B v).stop) :
    D.block.P ≤ (B v).atN i := by
  rw [a.seam.src.cut]
  exact (a.stage b).below h a.seam.src.covered e

theorem stop : Plot D B l := by
  intro v b
  rcases lt_or_ge v D.base with h|h
  · rw [D.fixed h,D.cols_old _ h,D.fixed_page a.seam.prior h]
    exact (span_id m _).symm
  exact D.full_stop _ _ h fun e => e ▸ a.wide

end Mounted

def Extra (D : Layout m) (B : Book) (u i v j : ℕ) (f : Fn) :=
  let a := D.cols B u
  let b := D.cols B v
  wall m (j+1) ≤ (B v).stop → 0<a.inc i →
    a.inc i = b.inc j ∧ ∀ t, 0<t → t≤a.inc i →
      Through m (D.dest B) (m+1) (D.level u) (a i+t) (D.level v) (b j+t) (grow a b f)

structure Chart (D : Layout m) (B : Book) (l : ℕ) : Prop extends Routing D B l where
  path : Trail m (D.dest B) (out D.block) (D.level l) (D.dest B (D.level l)).stop
  atN : ∀ ⦃u⦄, u≤l → ∀ i, i≤(B u).stop → (u<D.base → i<(B u).stop) →
    (D.dest B (D.level u)).atN (span m (D.cols B u) i)=D.block.φ ((B u).atN i)
  extra ⦃u i v j : ℕ⦄ ⦃f : Fn⦄ : v≤l → Edge m B (m+1) u i v j f → Extra D B u i v j f

namespace Chart
variable (h : Chart D B l)
include h

theorem before (b : u ≤ l) :
    Trail m (D.dest B) (out D.block) (D.level u) (D.dest B (D.level u)).stop := by
  rcases b.eq_or_lt with rfl|e
  · exact h.path
  have t := D.level_mono e
  have r := h.path.drop t.le
  rwa [endAt,if_neg t.ne] at r

theorem trimmed (b : u ≤ l) : Chart D B u :=
  ⟨⟨h.old,fun _ e => h.stop _ (e.trans b),fun _ _ _ _ _ _ p c => h.edges p (c.trans b)⟩,
    h.before b,fun _ e => h.atN (e.trans b),fun _ _ _ _ _ e => h.extra (e.trans b)⟩

theorem track (b : u ≤ l) :
    Track (out D.block) (D.dest B (D.level u)).atN (span m (D.cols B u) (B u).stop) :=
  (h.stop _ b) ▸ (h.before b).track

theorem stretch (b : u≤l) (d : x < (B u).stop) :
    YNext.Tower.Stretch D.block (scaled m (D.cols B u))
      (B u).atN (D.dest B (D.level u)).atN x :=
  ⟨(h.track b).slice (scaled_stop d.le _ _),
    fun _ e => h.atN b _ (e.trans d.le) (fun _ => e.trans_lt d)⟩

theorem width (a : Mounted D B l) (b : u≤l) (p : 0<x) (e : x < (B u).stop) :
    YNext.width D.block ((B u).atN x)=(scaled m (D.cols B u)).inc (x-1) := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have z := (a.stage b).track.edge x e.le
  rw [YNext.Exact.width_eq z,Nat.succ_sub_one]
  exact (h.stretch b e).inner_len (Nat.lt_succ_self _)

end Chart
end GapStudy.Station
