import Station.Turn

/-! A completed family at the third physical row. Its new members
are consecutive on the parent path and expose the full source
segment, one point at a time. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
open YNext.Band (Face Vertical Aligned Stretch liftAt more lift_low lift_high)
variable {m i j n x y l : ℕ} {f g : Fn} {k : Block} {r : Line} {X : Diagram}

theorem amt (p : Regular X r n) (a : Face r f g l) : r.count=l+1 := by
  have t : Track X f (l+1) := by
    refine ⟨fun i b => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|d
    · rw [←a.pivot,←a.center]
      exact p.center
    exact p.cell (a.cell _ d)
  exact p.front.same_index t a.left a.center

structure Ramp (k : Block) (f : Fn) (n : ℕ) : Prop where
  block : AtBlock k
  pivot : k.P=3
  room : 3<k.X.length
  initial : k.row 3=quad 0 1 2 3
  track : Track (out k) f n
  limit : 2<n
  a : k.φ 0=f 0
  b : k.φ 1=f 1
  c : k.φ 2=f n

def ramp (k : Block) : Fn
  | 0 => k.φ 2
  | j+1 => k.φ 3+j

namespace Ramp
variable (p : Ramp k f n)
include p

theorem face : Face (k.row 3) id (fun t => 2+t) 1 := by
  rw [p.initial]
  refine ⟨by decide,rfl,rfl,rfl,?_⟩
  intro i l
  rw [show i=0 by omega]
  exact ⟨0,by decide,rfl,rfl,rfl⟩

theorem stretch : Stretch k id f 2 (n-2) 2 := by
  have t := p.limit
  refine ⟨by decide,?_,?_⟩
  · rw [lift_high le_rfl,Nat.add_sub_of_le t.le]
    exact p.track
  intro i b
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact p.a.symm
  · exact p.b.symm
  rw [lift_high le_rfl,Nat.add_sub_of_le t.le]
  exact p.c.symm

omit p in
theorem line_up (k : Block) (n : ℕ) : Aligned k (fun t => 2+t) (ramp k) 2 (n-2) 1 := by
  intro i e j a
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · rw [lift_low (by decide : 1<2),Nat.add_comm 1]
    rfl
  have y : i=0 := by omega
  subst i
  rw [more,if_neg (by decide)] at a
  obtain rfl := Nat.eq_zero_of_le_zero a
  rfl

theorem scan : k.InScan 3 (k.row 3) := p.block.complex p.pivot.le p.room p.face.large

theorem limit_pad : (k.pad 3).length=n-2 :=
  YNext.Band.Face.pad_length p.face p.block p.scan p.stretch

theorem vertical (a : 0 < i) (b : i<n) : Vertical (out k) f (ramp k) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have d := YNext.Band.Face.grow p.face p.block p.scan p.stretch (line_up _ _) rfl
    (j:=j) (by rw [more,if_pos rfl];omega)
  have e : liftAt 2 (n-2) 1+j=j+1 := by rw [lift_low (by decide : 1<2)];omega
  rw [e] at d
  exact d

theorem place (a : 0 < i) (b : i<n) : Site (out k) (ramp k i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  have q := p.block.below p.pivot.le p.room
  have t := p.block.pos_φ p.pivot.le
  rw [p.limit_pad] at q
  rw [ramp]
  exact ⟨by omega,by omega⟩

theorem size (a : 0 < i) (b : i<n) : (line (out k) (ramp k i)).count=i+1 :=
  amt (Regular.of_path p.block.out_std (p.place a b)) (p.vertical a b)

theorem first : Qedge (out k) (ramp k 0) (ramp k 1) := by
  have a := Exact.thin_width p.block p.pivot.le p.room (by rw [p.initial];decide)
  have b := (Exact.same_iff p.block p.pivot.le p.room).mp a
  rw [p.initial] at b
  exact b

theorem runs (l : i<n) : Track (out k) (ramp k) i := by
  refine ⟨?_⟩
  intro j b
  rcases j with _|j
  · exact p.first
  exact (Exact.members p.block p.pivot.le p.room).edge j (by rw [p.limit_pad];omega)

#print axioms runs
#print axioms vertical
end Ramp
end GapStudy.Station
