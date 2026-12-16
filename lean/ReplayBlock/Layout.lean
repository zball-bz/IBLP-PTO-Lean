import ReplayBlock.Shape

/-! A single address function for the whole physical block.
The source and the target segment may be the same. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Tower (Warp)
variable {m i j n s u v x y : ℕ} {B E : Book} {k : Block}

structure Layout (m : ℕ) where
  block : Block
  caller : Book
  base : ℕ
  offset : ℕ
  col : ℕ
  grade : ℕ
  delay : ℕ
  reindex : Warp
  positive : 0<col
  small : grade≤m
  tail : ∀ i, col ≤ i → reindex i=i+delay

namespace Layout
variable (D : Layout m)

abbrev land := D.base+D.offset
abbrev atCol := D.reindex D.col
def level (s : ℕ) := if s<D.base then s else s+D.offset

theorem fixed (h : s<D.base) : D.level s=s := if_pos h
theorem new (h : D.base≤s) : D.level s=s+D.offset := if_neg h.not_gt
@[simp] theorem now : D.level D.base=D.land := D.new le_rfl
theorem level_mono : StrictMono D.level := push_strict _ _
theorem level_old (h : s<D.base) : D.level s < D.land := (D.level_mono h).trans_eq D.now
theorem level_new (h : D.base<s) : D.land < D.level s := D.now.symm.trans_lt (D.level_mono h)
theorem land_sub (h : D.base≤s) : D.level s-D.offset=s := by rw [D.new h];omega

def cols (B : Book) (s : ℕ) : Warp :=
  if s<D.base then plain else if s=D.base then D.reindex else rates m D.block (B s)

theorem cols_old (B : Book) (h : s<D.base) : D.cols B s=plain := if_pos h
@[simp] theorem cols_base (B : Book) : D.cols B D.base=D.reindex := by simp [cols]
theorem cols_new (B : Book) (h : D.base<s) : D.cols B s=rates m D.block (B s) := by
  rw [cols,if_neg h.not_gt,if_neg h.ne']

abbrev startPage (B : Book) :=
  glued m B D.caller D.base D.land D.col D.grade (B D.base).stop D.delay D.reindex D.block D.land

def whole (B : Book) (s : ℕ) :=
  if s=D.land then D.startPage B else afterPage m D.block (B (s-D.offset))

def dest (B : Book) : Book := fun s =>
  if s<D.land then D.caller s else (D.whole B s).trim (D.whole B s).stop

def image (a : Mark m) : Mark m :=
  if a.level<D.base then a
  else key m (D.dest a.book) (D.level a.level) (D.cols a.book a.level a.column)

theorem dest_prior (B : Book) (p : u<D.land) : D.dest B u=D.caller u := if_pos p

theorem dest_base (B : Book) :
    D.dest B D.land = (D.startPage B).trim (D.startPage B).stop := by simp [dest,whole]

theorem dest_new (B : Book) (p : D.base<u) :
    D.dest B (D.level u) = (afterPage m D.block (B u)).trim (afterPage m D.block (B u)).stop := by
  have h := D.level_new p
  simp [dest,whole,h.not_gt,h.ne',D.land_sub p.le]

theorem closed (B : Book) (p : D.land≤v) : (D.dest B v).trim (D.dest B v).stop=D.dest B v := by
  rw [dest,if_neg p.not_gt]
  exact Page.trim_trim _ le_rfl

@[simp] theorem start_stop (B : Book) : (D.startPage B).stop=(B D.base).stop+reach m D.delay := by
  simp [startPage,glued]

theorem fixed_page (p : ∀ v, v<D.base → B v=D.caller v) (l : u<D.base) :
    D.dest B u=B u := (D.dest_prior B (l.trans_le (Nat.le_add_right _ _))).trans (p u l).symm

theorem full_stop (B : Book) (u : ℕ) (a : D.base≤u) (l : u=D.base → top m D.col ≤ (B u).stop) :
    (D.dest B (D.level u)).stop=span m (D.cols B u) (B u).stop := by
  rcases a.eq_or_lt with rfl|h
  · rw [now,cols_base,dest_base,shift_after D.tail ((wall_lt ..).le.trans (l rfl))]
    exact D.start_stop B
  rw [D.dest_new B h,D.cols_new B h]
  rfl

theorem full_front {E : Book} (p : ∀ t, t<u → B t=E t) (l : s < D.level u) :
    D.dest B s=D.dest E s := by
  rcases lt_or_ge s D.land with b|b
  · rw [D.dest_prior _ b,D.dest_prior _ b]
  have t := (D.level_mono.lt_iff_lt.mp (D.now.trans_le b |>.trans_lt l))
  rw [dest,dest,if_neg b.not_gt,if_neg b.not_gt]
  suffices e : D.whole B s = D.whole E s by rw [e]
  rw [whole,whole]
  split
  · simp only [startPage,glued,Function.update_self,p _ t]
  rw [D.new t.le] at l
  rw [p _ (by unfold land at b;omega : s-D.offset<u)]

end Layout
end GapStudy.Station
