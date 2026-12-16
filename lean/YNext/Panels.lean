import YNext.OneYLower

/-! Read a completed column only up to the end of its own guard.
The physical output can be longer, because it may already contain
part of the next column. Snapshots forget precisely that extra part. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t a w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


abbrev size (s : GeneratedExpr) := s.val.values.length

theorem values_ext (e : s.val.values=t.val.values) : s=t := Subtype.ext (ZeroY.Expr.ext e)

theorem rho_inj (e : rho s=rho t) : s=t :=
  Ordinal.typein_injective GeneratedLt e

theorem rho_prefix (p : s.val.values <+: t.val.values) : rho s≤rho t := by
  have e : t.val.take (size s)=s.val := ZeroY.Expr.ext (List.prefix_iff_eq_take.mp p).symm
  have u := Numeric.path_take t.val (size s)
  rw [e] at u
  exact rho_le_of_path _ _ u

theorem nested (s : GeneratedExpr) (l : m≤n) :
    (child s m).val.values <+: (child s n).val.values :=
  List.prefix_iff_eq_take.mpr (Numeric.expandValues_nested_take _ _ l).symm

theorem old (s : GeneratedExpr) (n : ℕ) :
    s.val.values.dropLast <+: (child s n).val.values := by
  rw [List.prefix_iff_eq_take,List.length_dropLast,List.dropLast_eq_take]
  exact (Numeric.expandValues_take _ _ _).symm

theorem no_child (e : rho a < rho s) : s.val.values≠[] := (YCompare.source_step e).1

theorem path_le (u : Sound X) (p : Path X Y) : Shift.R Y≤Shift.R X := by
  rcases pathCases p with e|d
  · exact (congrArg Shift.R e.symm).le
  exact (des_lt u d).le

theorem prefix_lt (u : Sound Y) (p : X <+: Y) (z : X.length<Y.length) :
    Shift.R X<Shift.R Y := by
  rcases pathCases (Path.ofPrefix p) with rfl|h
  · omega
  exact des_lt u h

structure Panel where
  term : GeneratedExpr
  diagram : Diagram
  depth : ℕ
  cap : ℕ
  col : Tower.Grid
  valid : Path D diagram
  shallow : Shallow (depth+1) term.val
  good : Tower.Good (Tower.native term.val) depth cap (size term)
  draw : Full diagram (Tower.native term.val) col depth cap (size term)

namespace Panel
variable {P Q T : Panel}

def finish (P : Panel) (j : ℕ) :=
  P.col j (stop (Tower.native P.term.val) P.depth P.cap j)

def part (P : Panel) (j : ℕ) := P.diagram.take (P.finish j)

def out (P : Panel) :=
  if size P.term=0 then [] else P.part (size P.term-1)

theorem lim (P : Panel) (l : j<size P.term) : P.finish j≤P.diagram.length := P.draw.lim l

theorem pos (P : Panel) (l : j<size P.term) : 0<P.finish j :=
  (P.draw.col l).pos (Tower.tip_pos ..) le_rfl

theorem rise (P : Panel) (l : i<j) (u : j<size P.term) : P.finish i<P.finish j :=
  (P.draw.sep l u).trans_le ((P.draw.col u).le (Nat.zero_le _) le_rfl)

theorem part_length (P : Panel) (l : j<size P.term) : (P.part j).length=P.finish j := by
  rw [part,List.length_take,min_eq_left (P.lim l)]

theorem part_pre (P : Panel) (l : j<size P.term) : P.part j <+: P.out := by
  rw [out,if_neg (by omega : size P.term≠0)]
  exact List.take_prefix_take_left ((P.draw.col l).le le_rfl le_rfl |>.trans
    (show P.finish j≤P.finish (size P.term-1) from by
      rcases (show j≤size P.term-1 by omega).eq_or_lt with h|h
      · rw [h]
      exact (P.rise h (by omega)).le))

theorem pre (P : Panel) : P.out <+: P.diagram := by
  rw [out];split
  · exact List.nil_prefix
  exact List.take_prefix _ _

theorem sound (P : Panel) : Sound P.out :=
  sound030.ofPath (P.valid.trans (Path.ofPrefix P.pre))

theorem limit (P : Panel) (l : j<size P.term) : P.finish j≤P.out.length := by
  rw [←P.part_length l]
  exact (P.part_pre l).length_le

theorem last (P : Panel) (e : 0<size P.term) : P.out=P.part (size P.term-1) :=
  if_neg e.ne'

theorem last_length (P : Panel) (e : 0<size P.term) :
    P.out.length=P.finish (size P.term-1) := by
  rw [P.last e,P.part_length (by omega)]

theorem reads (P : Panel) : Tower.Reads P.depth P.cap P.term P.out :=
  ⟨P.valid.trans (Path.ofPrefix P.pre),P.shallow,P.good,P.col,
    P.draw.crop P.good P.pre le_rfl (fun _ _ => le_rfl) (fun _ l => P.limit l)⟩

theorem cost (P : Panel) : rho P.term≤Shift.R P.out := Tower.read_le P.reads

structure Extends (P Q : Panel) : Prop where
  words : P.term.val.values <+: Q.term.val.values
  saved : ∀ j, j<size P.term → P.part j=Q.part j

namespace Extends
theorem len (p : P.Extends Q) : size P.term≤size Q.term := p.words.length_le
theorem trans (p : P.Extends Q) (q : Q.Extends T) : P.Extends T :=
  ⟨p.words.trans q.words,fun _ l => (p.saved _ l).trans (q.saved _ (l.trans_le p.len))⟩

theorem smaller (p : P.Extends Q) (e : P.term ≠ Q.term) : size P.term<size Q.term :=
  p.len.lt_of_ne (fun h => e (values_ext (p.words.eq_of_length h)))

theorem prefix_out (p : P.Extends Q) : P.out <+: Q.out := by
  rcases Nat.eq_zero_or_pos (size P.term) with e|e
  · rw [out,if_pos e];exact List.nil_prefix
  rw [P.last e,p.saved _ (by omega)]
  exact Q.part_pre ((show size P.term-1<size P.term by omega).trans_le p.len)

theorem strict (p : P.Extends Q) (e : P.term≠Q.term) : Shift.R P.out < Shift.R Q.out := by
  have h := p.smaller e
  apply prefix_lt Q.sound p.prefix_out
  rcases Nat.eq_zero_or_pos (size P.term) with z|z
  · rw [out,if_pos z,List.length_nil]
    exact (Q.pos (show 0<size Q.term by omega)).trans_le (Q.limit (by omega))
  rw [P.last z,p.saved _ (by omega),Q.part_length (by omega)]
  exact (Q.rise (by omega : size P.term-1<size P.term) h).trans_le (Q.limit h)
end Extends
end Panel
end YNext.Book
