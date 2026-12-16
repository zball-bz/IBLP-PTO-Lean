import Station.Rim

/-! Join a preserved prefix to the copied part of the source segment.
The column map below the cut may skip arbitrary whole stations. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y d : ℕ} {B E : Book} {k : Block} {f F : Fn}

structure Seam (m : ℕ) (B E : Book) (u v c s n d : ℕ) (F : Fn) (k : Block) : Prop where
  src : Surface m B u c s n k
  prior : ∀ r, r<u → B r=E r
  levels : u≤v
  strict : StrictMono F
  zero : 0<u → F 0=0
  target : 0<F c
  tail : ∀ j, c≤j → F j=j+d
  old : Rim m E (out k) v (wall m (F c)+s)
  map : ∀ x, x<cell m c s → (E v).atN (span m F x)=k.φ ((B u).atN x)
  low : ∀ ⦃t r i j f⦄, Direct m B t r i u j f → cell m j t < cell m c s →
    Sent m E u v F t r i j f

def reach (m d : ℕ) := d*Station.width m
def stitch (cut r : ℕ) (f g : Fn) (x : ℕ) := if x<cut then f x else g (x-r)

def glued (m : ℕ) (B E : Book) (u v c s n d : ℕ) (F : Fn) (k : Block) :=
  let cut := cell m (F c) s
  let p := stitch cut (reach m d) (E v).atN (k.φ ∘ (B u).atN)
  Function.update E v (⟨n+reach m d,p,fun i => if i<cut then (E v).row i else line (out k) (p i)⟩ : Page)

theorem wall_shift (m i d) : wall m (i+d)=wall m i + reach m d := wall_add ..
theorem cell_shift (m i d t) : cell m (i+d) t=cell m i t+reach m d := by
  rw [cell,cell,wall_shift];omega

theorem after_slot (l : cell m c s ≤ cell m i t) (p : t≤m+1) : c ≤ i := by
  by_contra! h
  exact (slot_lt h p).not_ge ((wall_lt m c s).le.trans l)

namespace Seam
variable (a : Seam m B E u v c s n d F k)
local notation "M" => glued m B E u v c s n d F k
include a

omit a in
theorem front (_a : Seam m B E u v c s n d F k) : Front E M v (wall m (F c)+s) := by
  refine ⟨fun _ t => (Function.update_of_ne t.ne _ _).symm,?_,?_⟩
  · intro i l
    have e : i<cell m (F c) s := by unfold cell;omega
    simp [glued,stitch,e]
  intro i l
  have e : i<cell m (F c) s := by unfold cell;omega
  simp [glued,e]

theorem prior_eq (l : w<u) : M w=B w :=
  ((a.front).old _ (l.trans_le a.levels)).symm.trans (a.prior _ l).symm

theorem after (h : cell m c s≤x) :
    span m F x=x+reach m d := by
  obtain ⟨l,r,t,rfl⟩ := covers (m:=m) (by have := cell_pos m c s;omega : 2≤x)
  have z : c≤l := by
    by_contra! e
    have a := wall_mono (m:=m) (show l+1≤c from e)
    rw [wall_next] at a
    have i := wall_lt m c s
    omega
  rw [span_at _ _ _ t,a.tail _ z,wall_shift]
  omega

theorem low_slot (h : x<cell m c s) : span m F x ≤ wall m (F c)+s := by
  have u := span_strict (m:=m) a.strict h
  rw [span_cell _ _ _ a.src.level,cell] at u
  omega

theorem high (h : cell m c s≤x) : cell m (F c) s ≤ x+reach m d := by
  rw [a.tail _ le_rfl,cell_shift];omega

theorem at_high (h : cell m c s≤x) :
    (M v).atN (x+reach m d)=k.φ ((B u).atN x) := by
  simp only [glued,Function.update_self,stitch,if_neg (a.high h).not_gt,
    Nat.add_sub_cancel,Function.comp_apply]

theorem row_high (h : cell m c s≤x) :
    (M v).row (x+reach m d)=line (out k) (k.φ ((B u).atN x)) := by
  rw [← a.at_high h]
  simp only [glued,Function.update_self,if_neg (a.high h).not_gt]

theorem send (x : ℕ) : (M v).atN (span m F x)=k.φ ((B u).atN x) := by
  rcases lt_or_ge x (cell m c s) with l|l
  · exact (a.front.addr _ (a.low_slot l)).symm.trans (a.map _ l)
  rw [a.after l,a.at_high l]

theorem quiet (i t : ℕ) (p : t≤m) (l : cell m i t<cell m c s) :
    YNext.width k ((B u).atN (cell m i t))=0 := by
  have e : cell m i t=wall m i+t+1 := by unfold cell;omega
  have v := a.src.path.track.edge (wall m i+t) (by have := a.src.covered; omega)
  rw [e,Exact.width_eq v,←a.map _ (by omega),←a.map _ (by omega),
      span_at _ _ _ (by unfold Station.width;omega),←e,span_cell _ _ _ (p.trans (Nat.le_succ _))]
  have d := a.low_slot l
  rw [span_cell _ _ _ (p.trans (Nat.le_succ _))] at d
  have r := a.old.data.track.edge (wall m (F i)+t) (by unfold cell at d;omega)
  rw [show cell m (F i) t=wall m (F i)+t+1 by unfold cell;omega,r.inner]
  rfl

theorem rate (l : cell m c s≤x) (e : x≤n) : YNext.width k ((B u).atN x)=0 :=
  a.src.rate a.quiet l e

end Seam
end GapStudy.Station
