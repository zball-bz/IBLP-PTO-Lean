import IBLP030

/-!
Pure numerical part of the staircase proof by hzyhhzy. Derived
from IBLP030, Survey through SurveyRaw, with a smaller interface.
https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean
Regenerate with main-next/survey.py. No abstract Gamma or reflection
is used below. The proof of the new hypotheses is in PanelStair.
-/
set_option autoImplicit false

namespace IBLP.WF030
open Board Block Pos

structure VisiblePart (k : Block) (s t : Board) : Prop extends k.SetUp where
  cap : k.P≤s.nxt
  raw : t.raw=k.front s.nxt
  endLine : t.nxt=k.φ s.nxt
  hits : k.Hits s.raw.length
  targetRows : Rows t.raw
  path : ∀ {i j}, s.edge i j → t.Arc (k.φ i) (k.mid s t j) (k.φ j)

structure NumericSurvey (k : Block) (s t : Board) (a u m : Nat) (R : Nat → Line) :
    Prop extends Stair s a u m R where
  got : VisiblePart k s t
  startEdge : t.edge (k.φ a) (k.φ u)
  endAt' : t.tip=k.φ s.tip
  sub : s.raw++deck R m <+: k.X.dropLast

variable {s t : Board} {k : Block} {a u m i l x y b : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem limit : s.nxt+m<k.X.length := by
  have l := d.sub.length_le
  rw [List.length_append,deck_length,List.length_dropLast] at l
  unfold nxt;omega

theorem high (i : Nat) : k.P≤s.nxt+i := Nat.le_trans d.got.cap (Nat.le_add_right _ _)

theorem row (h : i≤m) : k.row (s.nxt+i)=R i := by
  have e : s.nxt+i≤(s.raw++deck R m).length := by
    rw [List.length_append,deck_length,nxt];omega
  exact (lineInitial (d.sub.trans (List.dropLast_prefix _)) e
    (by unfold nxt;omega)).trans (deckAt _ _ h)

theorem scan (h : i≤m) : k.InScan (s.nxt+i) (R i) :=
  ⟨d.got.toSetUp,d.high _,by have := d.limit;omega,d.row h,d.form h⟩

theorem plate (i) : t.raw <+: k.front (s.nxt+i) := by
  rw [d.got.raw]
  exact d.got.toSetUp.prior d.got.cap (Nat.le_add_right _ _)

theorem startEmpty (p : i≤m) : k.fill (s.nxt+i) s.tip=[] := by
  have h := (d.scan p).firstEmpty
  rwa [d.head p] at h

theorem direct (h : i≤m) (p : l<i) :
    (s.nxt+l)∈(R i).marks ∧
    Strand (line k.X) ((k.row (s.nxt+i)).paired (s.nxt+l)) (s.nxt+l) (s.nxt+l) := by
  have q := d.form h
  have a : Cell (R i) (R l).pivot (R l).center (s.nxt+l) :=
    (d.cell h).mpr (.inr ⟨l,p,rfl,rfl,rfl⟩)
  rw [d.marks h,d.row h,a.paired q.toShape]
  have o := below (d.piv (i:=l) (by omega))
  exact ⟨List.mem_range'_1.mpr (by omega),.last (by omega) (congrArg Line.pivot (d.row (by omega)))⟩

theorem retained (h : i≤m) (p : l<i) : k.kept (s.nxt+i) (s.nxt+l) := by
  have c := d.scan h
  have a := d.direct h p
  exact c.highKept c.lo c.hi (by rw [c.row];exact a.1) a.2 (d.high _)

theorem star (h : i≤m) (p : l<i) : k.retains (s.nxt+i) (s.nxt+l) :=
  SetUp.basicMark (d.retained h p)

theorem fill (h : i≤m) (p : l<i) (hist : k.PriorPivots (k.atRaw (s.nxt+i))) :
    k.fill (s.nxt+i) (s.nxt+l)=k.pad (s.nxt+l) := by
  have c := d.scan h
  have a := d.direct h p
  have z := (c.probe c.lo c.hi hist (by rw [c.row];exact a.1) (d.retained h p) a.2).2
  have t := d.star h p
  unfold retains at t
  rw [Block.fill,if_pos t,z,if_pos (d.high _)]

end NumericSurvey
end IBLP.WF030

/-! ## NumericSurveyRows -/
/-! Induct through the old staircase with the real frozen book. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i l x y b : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem filledStep (h : i≤m)
    (prev : ∀ j, j<i → k.pad (s.nxt+j)=k.mid s t (R j).center)
    (prior : k.PriorPivots (k.atRaw (s.nxt+i))) :
    k.WellFilled (s.nxt+i) (R i) := by
  have c := d.scan h
  have chain : ∀ x y b, Cell (R i) x y b → t.Arc (k.φ x) (k.fill (s.nxt+i) b) (k.φ y) := by
    intro x y b cell
    rcases (d.cell h).mp cell with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
    · rw [d.startEmpty h];exact .single d.startEdge
    rw [d.fill h q prior,prev _ q];exact d.got.path (d.central _ (by omega))
  refine ⟨c,?_,?_,?_⟩
  · intro x y b m
    exact (List.pairwise_cons.mp (List.pairwise_append.mp (chain _ _ _ m).sorted).1).2
  · intro x y b m z l
    exact ((chain _ _ _ m).inRange l).2
  · intro x y b m n
    rcases (d.cell h).mp m with ⟨rfl,rfl,rfl⟩|⟨j,q,rfl,rfl,rfl⟩
    · exact (n (d.startEmpty h)).elim
    rw [d.fill h q prior];exact ⟨d.high _,Nat.le_refl _⟩

theorem inductionStep (l : i≤m+1) :
    k.Hits (s.raw.length+i) ∧
    ∀ j, j<i → k.WellFilled (s.nxt+j) (R j) ∧ k.pad (s.nxt+j)=k.mid s t (R j).center := by
  induction i with
  | zero => exact ⟨d.got.hits,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ i ih =>
    obtain ⟨hits,rest⟩ := ih (by omega)
    have le : i≤m := by omega
    have p := d.scan le
    have eq : s.raw.length+i+1=s.nxt+i := by unfold nxt;omega
    have prev : k.PriorPivots (k.atRaw (s.nxt+i)) := by
      rw [←eq]
      exact hits.pre p.toSetUp (by rw [eq];exact p.lo) (by have := p.hi;omega)
    have v := d.filledStep le (fun _ l => (rest _ l).2) prev
    have a := d.got.path (d.central _ le)
    have z := v.hit d.got.targetRows (d.plate i) a
    have pad := v.align d.got.targetRows (d.plate i) a
    refine ⟨hits.extend (by rw [eq];exact z),?_⟩
    intro j h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · subst j;exact ⟨v,pad⟩
    exact rest j e

theorem hits : k.Hits (s.raw++R 0::rest R m).length := by
  rw [←deck_eq,List.length_append,deck_length];exact (d.inductionStep (Nat.le_refl _)).1

theorem filled (h : i≤m) : k.WellFilled (s.nxt+i) (R i) :=
  ((d.inductionStep (Nat.le_refl _)).2 i (Nat.lt_succ_of_le h)).1

theorem pad (h : i≤m) : k.pad (s.nxt+i)=k.mid s t (R i).center :=
  ((d.inductionStep (Nat.le_refl _)).2 i (Nat.lt_succ_of_le h)).2

theorem family (h : i≤m) :
    FamilyData (k.full (s.nxt+i)) (k.φ (s.nxt+i)) (k.pad (s.nxt+i)) :=
  (d.filled h).family d.got.targetRows (d.plate i) (d.got.path (d.central _ h))

theorem fillEq (h : i≤m) (p : l<i) :
    k.fill (s.nxt+i) (s.nxt+l)=k.pad (s.nxt+l) := by
  have c := d.scan h
  have z := (d.inductionStep (show i≤m+1 by omega)).1
  have eq : s.raw.length+i+1=s.nxt+i := by unfold nxt;omega
  apply d.fill h p
  rw [←eq]
  exact z.pre c.toSetUp (by rw [eq];exact c.lo) (by have := c.hi;omega)

theorem fillAgree (h : i<m) (c : Cell (R i) x y b) :
    k.fill (s.nxt+(i+1)) b=k.fill (s.nxt+i) b := by
  rcases (d.cell (Nat.le_of_lt h)).mp c with ⟨rfl,rfl,rfl⟩|⟨l,e,rfl,rfl,rfl⟩
  · rw [d.startEmpty h,d.startEmpty (Nat.le_of_lt h)]
  rw [d.fillEq h (Nat.lt_succ_of_lt e),d.fillEq (Nat.le_of_lt h) e]

end NumericSurvey
end IBLP.WF030

/-! ## NumericSurveyMarks -/
/-! The marks on every member of a copied staircase form the whole
    interval from the first row of the seat to the row before it. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m n i j y v : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem eqAt (i : Nat) : t.nxt+(k.φ (s.nxt+i)-t.nxt)=k.φ (s.nxt+i) := by
  rw [d.got.endLine]
  apply Nat.add_sub_of_le
  rcases Nat.eq_zero_or_pos i with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt (d.got.siteOrder d.got.cap (by omega : s.nxt<s.nxt+i) k.m)

theorem fullMarks (h : i≤m) :
    (k.full (s.nxt+i)).marks=List.range' t.nxt (k.φ (s.nxt+i)-t.nxt) := by
  have p := d.filled h
  apply List.Perm.eq_of_pairwise (le:=fun x y : Nat => x≤y)
    (fun _ _ _ _ a b => Nat.le_antisymm a b) (markSort _ _ _)
    ((List.pairwise_lt_range' 1).imp (fun a => Nat.le_of_lt a))
  apply (List.perm_ext_iff_of_nodup p.marks ((List.pairwise_lt_range' 1).imp
    (fun a => Nat.ne_of_lt a))).mpr
  intro x
  rw [List.mem_range'_1,d.eqAt i,d.got.endLine,d.got.toSetUp.cover d.got.cap]
  constructor
  · intro g
    obtain ⟨x,y,z,c,_,q,j,l,w⟩ := p.marked g
    have mb := (p.oldMark (List.mem_of_mem_drop (c.right p.shape.toShape)) q).1
    rw [d.marks h,List.mem_range'_1] at mb
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le mb.1
    have lt : b<i := by omega
    rw [d.fillEq h lt] at l
    exact ⟨b,lt,j,l,w⟩
  rintro ⟨b,lt,j,l,rfl⟩
  exact WellFilled.keep (d.star h lt) (by rw [d.fillEq h lt];exact l)

theorem memberMarks (h : i≤m) (l : j≤(k.pad (s.nxt+i)).length) :
    (k.rowAt (s.nxt+i) j).marks=List.range' t.nxt (k.φ (s.nxt+i)-t.nxt+j) := by
  rw [rowAt,nativeMarks _ _ l,d.fullMarks h,←List.range'_append_1]
  rw [d.eqAt i]

end NumericSurvey
end IBLP.WF030

/-! ## NumericSurveyCells -/
/-! Crossing from one old row to the next. compTo on the next row
    and compFrom on the preceding row give the same internal pairs. -/
namespace IBLP
open WF030
variable {r : Line} {T : List Nat} {i j n x y b : Nat}

namespace WF030.NumericSurvey
open Board Block
variable {k : Block} {s t : Board} {R : Nat → Line} {m a u : Nat}
variable (d : NumericSurvey k s t a u m R)
include d

theorem fullCell (l : i<m) :
    Cell (k.full (s.nxt+(i+1))) x y b ↔
    Cell (k.full (s.nxt+i)) x y b ∨
      ∃ j, j≤(k.pad (s.nxt+i)).length ∧
        pathAt (k.full (s.nxt+i)).pivot (k.pad (s.nxt+i)) (k.full (s.nxt+i)).center j=x ∧
        pathAt (k.full (s.nxt+i)).pivot (k.pad (s.nxt+i)) (k.full (s.nxt+i)).center (j+1)=y ∧
        k.φ (s.nxt+i)+j=b := by
  have q := d.filled (Nat.le_of_lt l)
  have p := d.filled (i:=i+1) l
  have z := d.steps i l
  rw [q.pivot,q.center]
  have e := d.fillEq (i:=i+1) l (Nat.lt_succ_self i)
  constructor
  · intro cell
    obtain ⟨a,c,g,h,j,v,rfl,rfl,rfl⟩ := p.decode cell
    rcases z.cells.mp h with h|⟨rfl,rfl,rfl⟩
    · rw [d.fillAgree l h] at v ⊢
      exact .inl (q.col h v)
    rw [e] at v ⊢
    exact .inr ⟨_,v,rfl,rfl,rfl⟩
  rintro (cell|⟨j,v,rfl,rfl,rfl⟩)
  · obtain ⟨a,c,g,h,j,v,rfl,rfl,rfl⟩ := q.decode cell
    rw [←d.fillAgree l h] at v ⊢
    exact p.col (z.cells.mpr (.inl h)) v
  rw [←e] at v ⊢
  exact p.col z.added v

theorem linkCells (l : i<m) :
    let v := s.nxt+i
    let r := k.rowAt v (k.pad v).length
    let u := k.rowAt (s.nxt+(i+1)) 0
    Cell u x y b ↔ Cell r x y b ∨ x=r.pivot ∧ y=r.center ∧ b=k.φ v+(k.pad v).length := by
  have q := d.family (Nat.le_of_lt l)
  have p := d.family (i:=i+1) l
  dsimp only
  rw [rowAt,rowAt,p.baseCell,d.fullCell l,q.cells (Nat.le_refl _),q.pivotAt (Nat.le_refl _),
    q.centerAt (Nat.le_refl _)]
  constructor
  · rintro (h|⟨j,v,z,w,b⟩)
    · exact .inl (.inl h)
    rcases Nat.eq_or_lt_of_le v with e|e
    · subst j;exact .inr ⟨z.symm,w.symm,b.symm⟩
    exact .inl (.inr ⟨_,e,z,w,b⟩)
  rintro ((h|⟨j,v,z,w,b⟩)|⟨x,y,b⟩)
  · exact .inl h
  · exact .inr ⟨_,Nat.le_of_lt v,z,w,b⟩
  exact .inr ⟨_,Nat.le_refl _,x.symm,y.symm,b.symm⟩

end WF030.NumericSurvey
end IBLP

/-! ## NumericSurveyJoin -/
/-! The last new member of old row i and the first new member of old
    row i+1 are adjacent work rows of one staircase. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem position (h : i≤m) (l : j≤(k.pad (s.nxt+i)).length) :
    t.edge (k.rowAt (s.nxt+i) j).pivot (k.rowAt (s.nxt+i) j).center := by
  have p := d.filled h
  have q := d.family h
  rw [rowAt,q.pivotAt l,q.centerAt l,p.pivot,p.center]
  have r := d.got.path (d.central i h)
  rw [←d.pad h] at r
  exact r.step l

theorem topCenter (h : i≤m) :
    (k.rowAt (s.nxt+i) (k.pad (s.nxt+i)).length).center=k.φ (R i).center := by
  rw [rowAt,(d.family h).topCenter,(d.filled h).center]

theorem join (h : i<m) :
    NextRow (k.rowAt (s.nxt+i) (k.pad (s.nxt+i)).length) (k.rowAt (s.nxt+(i+1)) 0)
      (k.φ (s.nxt+i)+(k.pad (s.nxt+i)).length) := by
  have lo := Nat.le_of_lt h
  have p := d.filled lo
  have u := d.filled (i:=i+1) h
  have q := d.family lo
  have v := d.family (i:=i+1) h
  have r := d.steps _ h
  have z := d.got.step (d.high i)
  rw [Nat.add_assoc] at z
  have a := Nat.le_refl (k.pad (s.nxt+i)).length
  have l := Nat.zero_le (k.pad (s.nxt+(i+1))).length
  refine ⟨q.rowForm a,by rw [←z];exact v.baseShape,?_,?_,?_,?_,?_,?_⟩
  · rw [d.topCenter lo,rowAt,v.pivot,u.pivot,r.pivot]
  · rw [rowAt,rowAt,v.minAt l,q.minAt a,u.first,p.first,r.minPt]
  · rw [rowAt,rowAt,v.headAt l,q.headAt a,u.head,p.head,r.first]
  · rw [rowAt,v.father,u.father,r.last,d.fillEq (i:=i+1) h (Nat.lt_succ_self i)]
  · rw [d.memberMarks (i:=i+1) h l,d.memberMarks lo a,Nat.add_zero,z]
    have e := d.eqAt i
    rw [show k.φ (s.nxt+i)+(k.pad (s.nxt+i)).length+1-t.nxt=
      k.φ (s.nxt+i)-t.nxt+(k.pad (s.nxt+i)).length+1 by omega,List.range'_1_concat,
      ←Nat.add_assoc,e]
  · exact d.linkCells h

theorem first : Start t (k.φ a) (k.φ u) (k.rowAt s.nxt 0) := by
  have l := Nat.zero_le m
  have q := d.filled l
  have f := d.family l
  rw [Nat.add_zero] at q f
  have z : (k.row s.nxt).marks=[] := by rw [q.row];exact d.start.ink
  have eq := d.got.blank d.got.cap q.hi z
  have v := Nat.zero_le (k.pad s.nxt).length
  rw [rowAt]
  refine ⟨by rw [d.got.endLine];exact f.baseShape,?_,?_,?_,?_,?_⟩
  · rw [f.count v,eq,q.map.count,d.start.two]
  · rw [f.minAt v,q.first,d.start.min]
  · rw [f.pivot,q.pivot,d.start.piv]
  · rw [f.headAt v,q.head,d.start.head,d.endAt']
  rw [nativeMarks _ _ v,List.range'_zero,List.append_nil,eq]
  exact d.got.noMarks d.got.cap q.hi z

end NumericSurvey
end IBLP.WF030

/-! ## NumericSurveyChain -/
/-! Re-index the actual stream on the interval occupied by the seat.
    Consecutive positions are either within a family or at a join. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j l : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem terminal :
    t.nxt+k.spanLen s t m=k.φ (s.nxt+m)+(k.pad (s.nxt+m)).length := by
  rw [spanLen,←Nat.add_assoc,d.eqAt]

theorem bound : t.nxt+k.spanLen s t m+1=k.φ (s.nxt+(m+1)) := by
  rw [d.terminal,←Nat.add_assoc,d.got.step (d.high m)]

theorem locate (h : i≤k.spanLen s t m) :
    ∃ j, j≤m ∧ ∃ l, l≤(k.pad (s.nxt+j)).length ∧ k.φ (s.nxt+j)+l=t.nxt+i := by
  have c := d.got.toSetUp.cover (i:=m+1) (v:=t.nxt+i) d.got.cap
  obtain ⟨j,e,f⟩ := c.mp ⟨by rw [←d.got.endLine]; omega,by rw [←d.bound];omega⟩
  exact ⟨j,Nat.le_of_lt_succ e,f⟩

theorem read (p : l≤(k.pad (s.nxt+j)).length) (z : k.φ (s.nxt+j)+l=t.nxt+i) :
    k.chunk t i=k.rowAt (s.nxt+j) l := by
  rw [chunk,←z];exact d.got.point (d.high _) p

theorem advance (h : i<k.spanLen s t m) :
    NextRow (k.chunk t i) (k.chunk t (i+1)) (t.nxt+i) := by
  obtain ⟨j,q,l,p,z⟩ := d.locate (Nat.le_of_lt h)
  rw [d.read p z]
  rcases Nat.eq_or_lt_of_le p with rfl|small
  · have b : j<m := by
      rcases Nat.eq_or_lt_of_le q with eq|lt
      · subst j
        have := d.terminal;omega
      exact lt
    have n : k.φ (s.nxt+(j+1))+0=t.nxt+(i+1) := by
      rw [←Nat.add_assoc,d.got.step (d.high j),Nat.add_zero,z,Nat.add_assoc]
    rw [d.read (Nat.zero_le _) n,←z];exact d.join b
  have n : k.φ (s.nxt+j)+(l+1)=t.nxt+(i+1) := by omega
  rw [d.read small n,←z]
  exact (d.family q).neighbor small

theorem stair : Stair t (k.φ a) (k.φ u) (k.spanLen s t m) (k.chunk t) := by
  refine ⟨d.startEdge,?_,fun _ l => d.advance l,?_,?_⟩
  · have z : k.φ (s.nxt+0)+0=t.nxt+0 := by rw [Nat.add_zero s.nxt,d.got.endLine]
    rw [d.read (Nat.zero_le _) z,Nat.add_zero];exact d.first
  · intro i h
    obtain ⟨j,q,l,p,z⟩ := d.locate h
    rw [d.read p z];exact d.position q p
  rw [d.read (Nat.le_refl _) d.terminal.symm,d.topCenter (Nat.le_refl _),d.endAt,d.endAt']

end NumericSurvey
end IBLP.WF030

/-! ## NumericSurveyRaw -/
/-! There are no omitted rows before, within, or after the new seat. -/
namespace IBLP.WF030
open Board Block Pos
variable {s t : Board} {k : Block} {a u m i j l : Nat} {R : Nat → Line}

namespace NumericSurvey
variable (d : NumericSurvey k s t a u m R)
include d

theorem width :
    (k.done (s.nxt+m)).length=(t.raw++deck (k.chunk t) (k.spanLen s t m)).length := by
  rw [done,Nat.add_assoc,List.length_append,deck_length]
  have f := d.got.frontLength (d.high (m+1))
  rw [←d.bound,show t.nxt=t.raw.length+1 from rfl] at f
  omega

theorem stream (h : i≤k.spanLen s t m) :
    line (k.done (s.nxt+m)) (t.nxt+i)=k.chunk t i := by
  obtain ⟨j,q,l,p,z⟩ := d.locate h
  rw [chunk,←z]
  exact d.got.lookup (d.high j) p (Nat.add_le_add_left q _)

theorem assembles :
    k.done (s.raw++R 0::rest R m).length=
      t.raw++k.chunk t 0::rest (k.chunk t) (k.spanLen s t m) := by
  rw [←deck_eq,←deck_eq,List.length_append,deck_length,
    show s.raw.length+(m+1)=s.nxt+m by unfold nxt;omega]
  apply byLines d.width
  intro i lo hi
  by_cases left : i≤t.raw.length
  · have sub : t.raw <+: k.done (s.nxt+m) := by
      rw [done,Nat.add_assoc];exact d.plate _
    exact (lineInitial sub left lo).trans
      (lineInitial (List.prefix_append _ _) left lo).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t.nxt≤i by unfold nxt;omega)
  rw [List.length_append,deck_length] at hi
  have p : j≤k.spanLen s t m := by unfold nxt at hi;omega
  exact (d.stream p).trans (deckAt _ _ p).symm

end NumericSurvey
end IBLP.WF030

#print axioms IBLP.WF030.NumericSurvey.stair
#print axioms IBLP.WF030.NumericSurvey.assembles
