import YNext.Vertical
import IBLPShift.FiniteRoof

/-! The full staircase at the end of 022[m+2], including a vertical
at *every* offset. We will use its first two address tracks once. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {a b c d e i j l m n q t u v x y z : ℕ}


structure First (X : Diagram) (f g : ℕ → ℕ) (s : ℕ) : Prop where
  valid : Path D X
  head : ∀ i, i≤4 → f i=i
  base : line X 4=three 2 3 4
  front : Track X f (s+1)
  side : Track X g (s+1)
  tail : g (s+1)=X.length
  sep : f (s+1)<g 0
  face : ∀ i, 0< i → i≤s → Vertical X f g i

namespace Start

def seed : Diagram := four ++
  [short2 0 1 2 4 5, ⟨4,[0,1,2,3,4,5,6],[5]⟩,
   ⟨4,[0,1,2,3,4,5,6,7],[5,6]⟩, three 4 5 8]
def stage (m : ℕ) : Block := ⟨seed,m⟩
def left (i : ℕ) := if i<5 then i else site seed (i-5) 5
def right (m i : ℕ) := if i<3 then (stage m).φ (4+i) else (stage m).φ 7+(i-3)
def base (i : ℕ) := 4+i

theorem actual : seed=op IBLP.B 2 := by
  have e (i : ℕ) (l : i≤2) : native 5 (quad 0 1 4 5) [2,3] i =
      ⟨(quad 0 1 4 5).count+i+(betweenPts (quad 0 1 4 5) [2,3] i).length,
       (quad 0 1 4 5).lefts++[2,3].take i++betweenPts (quad 0 1 4 5) [2,3] i++
       (quad 0 1 4 5).rights++follows 5 i,List.range' 5 i⟩ := by
    have g : FamilyData (quad 0 1 4 5) 5 [2,3] := Bands.family_data 0
    exact Shift.line_ext (g.parts l).1 (g.parts l).2 (nativeMarks _ _ l)
  rw [expand_op (X:=IBLP.B) (by decide)]
  change seed=Bands.X (0+1)
  rw [Bands.step,Bands.X_len (0+1),Bands.floor,familyAll]
  change seed=(four++[native 5 (quad 0 1 4 5) [2,3] 0,
    native 5 (quad 0 1 4 5) [2,3] 1,native 5 (quad 0 1 4 5) [2,3] 2])++[three 4 5 8]
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide)]
  rfl
theorem run : ThreeRun seed 4 5 := by
  rw [actual,expand_op (X:=IBLP.B) (by decide)]
  exact Bands.blue 0
theorem trueBlock (m : ℕ) : AtBlock (stage m) := run.atBlock m
theorem len (m : ℕ) : (stage m).X.length=8 := rfl
theorem min (m : ℕ) : (stage m).A=4 := rfl
theorem piv (m : ℕ) : (stage m).P=5 := rfl

theorem early (l : i<4) : (stage m).φ i=i := (trueBlock m).old _ l
theorem head (i : ℕ) (l : i≤4) : left i=i := if_pos (by omega)
theorem front (m : ℕ) : Track (out (stage m)) left (m+5) := by
  constructor
  intro i l
  rcases lt_or_ge i 5 with t|t
  · have e : Qedge seed (left i) (left (i+1)) := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        exact ⟨by decide,by decide,rfl⟩
    exact (e.initial (List.dropLast_prefix _) (by
      have z : seed.dropLast.length=7 := rfl
      rw [z];unfold left;split
      · omega
      rw [show i+1-5=0 by omega];exact Nat.le_of_lt (by decide : site seed 0 5<7))).lift
        (trueBlock m).retained
  rw [left,left,if_neg t.not_gt,if_neg (by omega),show i+1-5=i-5+1 by omega]
  exact run.run (by omega : i-5<m+1)

theorem φ4 (m : ℕ) : (stage m).φ 4=site seed m 5 := run.before m

theorem source (m : ℕ) :
    Stretch (stage m) id left 4 (m+1) 4 := by
  refine ⟨by decide,?_,?_⟩
  · rw [lift_high le_rfl,show 4+(m+1)=m+5 by omega]
    exact front m
  intro i l
  rcases l.eq_or_lt with rfl|t
  · rw [lift_high le_rfl,id_eq,φ4,left,if_neg (by omega),show 4+(m+1)-5=m by omega]
  rw [lift_low t,head _ t.le,id_eq,early t]

theorem dest (m : ℕ) :
    Aligned (stage m) base (right m) 4 (m+1) 3 := by
  intro i l j u
  rw [lift_low (by omega),base]
  rcases l.eq_or_lt with rfl|t
  · rw [right,if_neg (by omega),show 3+j-3=j by omega]
  rw [more,if_neg (by omega)] at u
  rw [show j=0 by omega,Nat.add_zero,Nat.add_zero,right,if_pos t]

theorem seed_vert (l : 0< i) (u : i≤3) : Vertical seed id base i := by
  rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
  · refine ⟨by decide,rfl,rfl,rfl,?_⟩
    intro j b;rw [show j=0 by omega];exact ⟨0,by decide,rfl,rfl,rfl⟩
  · refine ⟨by decide,rfl,rfl,rfl,?_⟩
    intro j b
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact ⟨0,by decide,rfl,rfl,rfl⟩
    exact ⟨1,by decide,rfl,rfl,rfl⟩
  refine ⟨by decide,rfl,rfl,rfl,?_⟩
  intro j b
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact ⟨0,by decide,rfl,rfl,rfl⟩
  · exact ⟨1,by decide,rfl,rfl,rfl⟩
  exact ⟨2,by decide,rfl,rfl,rfl⟩

theorem all_vert (l : 0< i) (u : i≤m+4) : Vertical (out (stage m)) left (right m) i := by
  have move : ∀ t, 0<t → t≤3 → ∀ j, j≤more 4 (m+1) t →
      Vertical (out (stage m)) left (right m) (liftAt 4 (m+1) t+j) := by
    intro t lo hi j p
    exact Vertical.grow (seed_vert lo hi) (trueBlock m) (by rw [piv,base];omega)
      (by rw [len,base];omega) ((source m).slice (by omega))
      (fun i b => dest m i (by omega)) p
  rcases lt_or_ge i 3 with b|b
  · simpa only [lift_low (by omega : i<4),Nat.add_zero] using move i l b.le 0 (Nat.zero_le _)
  have g := move 3 (by decide) le_rfl (i-3) (by rw [more,if_pos rfl];omega)
  rw [lift_low (by decide : 3<4),Nat.add_sub_of_le b] at g
  exact g

theorem pad (m : ℕ) : ((stage m).pad 7).length=m+1 := by
  have h := trueBlock m
  have w : Face ((stage m).row 7) id base 3 := seed_vert (by decide) le_rfl
  have p := h.complex (v:=7) (by rw [piv];decide) (by rw [len];decide) w.large
  exact w.pad_length h p (source m)

theorem stop (m : ℕ) : right m (m+4)=(out (stage m)).length := by
  have h := trueBlock m
  have e : (stage m).P≤7 := by rw [piv];decide
  have u := h.frontLength (Nat.le_succ_of_le e)
  have s := h.step e
  rw [out,←h.finish,len,show 8-1=7 by rfl,Block.done]
  rw [←u,pad] at s
  rw [right,if_neg (by omega),show m+4-3=m+1 by omega]
  exact (Nat.succ.inj s).symm

theorem rate (p : 0< i) (u : i≤3) : width (stage m) (base i)=0 := by
  have h := trueBlock m
  have v : Vertical (stage m).X id base i := seed_vert p u
  have r : (stage m).P≤base i := by rw [piv,base];omega
  have b : base i<(stage m).X.length := by rw [len,base];omega
  have t : ((stage m).row (base i)).pivot=i := v.pivot
  have e : Qedge (stage m).X (i-1) i := by
    change Qedge seed (i-1) i
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;>
      exact ⟨by decide,by decide,rfl⟩
  rw [Exact.pivot h (h.complex r b v.large),t,Exact.width_eq e,early (by omega),early (by omega)]
  exact congrArg List.length ((e.initial (List.dropLast_prefix _)
    (by rw [List.length_dropLast,len];omega)).lift h.retained).inner

theorem side (m : ℕ) : Track (out (stage m)) (right m) (m+4) := by
  have h := trueBlock m
  have z : ∀ i, i≤3 → right m i=(stage m).φ (base i) :=
    fun i l => by
      have g := dest m i l 0 (Nat.zero_le _)
      rw [lift_low (by omega : i<4)] at g
      exact g
  constructor
  intro i l
  rcases lt_or_ge i 3 with t|t
  · have r : (stage m).P≤base (i+1) := by rw [piv,base];omega
    have b : base (i+1)<(stage m).X.length := by rw [len,base];omega
    have e : Qedge (stage m).X (base i) (base (i+1)) := by
      change Qedge seed (base i) (base (i+1))
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
        exact ⟨by decide,by decide,rfl⟩
    have w := (Exact.same_iff h r b).mp (rate (Nat.succ_pos _) t)
    rw [Block.row,e.father] at w
    rw [z i t.le,z (i+1) t]
    exact w
  rw [right,right,if_neg t.not_gt,if_neg (by omega),show i+1-3=i-3+1 by omega]
  have p := h.complex (v:=7) (by rw [piv];decide) (by rw [len];decide) (by change 1<(line seed 7).period;decide)
  have c : i-3+1≤((stage m).pad 7).length := by rw [pad];omega
  have lim := h.below p.lo p.hi
  exact ⟨by omega,by omega,h.inside_parent p c⟩

theorem first (m : ℕ) :
    First (op (op IBLP.B 2) (m+2)) left (right m) (m+3) := by
  rw [←actual,expand_op run.positive]
  have h := trueBlock m
  change First (out (stage m)) _ _ _
  refine ⟨h.out_std,fun i l => head _ (by omega),?_,(front m).slice (by omega),
    side m,stop m,?_,fun _ p q => all_vert p (by omega)⟩
  · rw [h.out_low (by decide) (by rw [len];decide)];rfl
  have d : left (m+5)=right m 0 := by
    rw [left,if_neg (by omega),right,if_pos (by decide),show m+5-5=m by omega]
    exact (φ4 m).symm
  rw [←d]
  exact (front m).strict (by omega) le_rfl

#print axioms first
end Start
end YNext.Band
