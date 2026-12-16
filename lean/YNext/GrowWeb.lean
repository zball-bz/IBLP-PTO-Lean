import YNext.Web

/-! Fully explicit initialization. Arming a track replaces exactly
the last row by the specified triple. The descent certificate for
that assignment is supplied by the previously verified seek. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open IBLP.Shift.AtBlock
open YNext.Tower
variable {f g : Sizes} {a : ℕ} {Z : Diagram}


namespace Web
open Init
local notation "N" => reserve d h a
local notation "M" => reserve d h (a+1)

def armed (X : Diagram) (g : Sizes) (a : ℕ) :=
  X.dropLast++[three (g (4*a+2)) (g (4*a+3)) X.length]

theorem arm (w : Init.Ready X f g d h a) (l : a<d) :
    Path X (armed X g a) ∧ Armed (armed X g a) f g d a M := by
  obtain ⟨U,r,e,q⟩ := w.read l
  let Y := armed X g a
  have u : Y=U++[three (g (4*a+2)) (g (4*a+3)) (U.length+1)] := by
    unfold Y armed; rw [e,List.dropLast_concat,List.length_append,List.length_singleton]
  have p : Path X Y := by rw [e,u];exact q.reads
  have before : U <+: X := by rw [e];exact List.prefix_append _ _
  have after : U <+: Y := by rw [u];exact List.prefix_append _ _
  have len : X.length=U.length+1 := by rw [e,List.length_append,List.length_singleton]
  have k : Y.length=U.length+1 := by rw [u,List.length_append,List.length_singleton]
  have next : M+1=N := reduce l
  have bound : g (spread a M)≤U.length := by
    have z := w.route.strict ((spread a).lt (by omega : M<N)) le_rfl
    rw [w.stop] at z;omega
  have t : Scaffold Y f g d a M := w.toScaffold.trim (by omega) (ghost ..)
    (bound.trans after.length_le) (fun i v b =>
       (lineInitial after (b.trans bound) v).trans (lineInitial before (b.trans bound) v).symm)
  have e0 : f (M+1)<g 0 := next.symm ▸ w.sep
  have e1 : f (M+1)≤U.length := e0.le.trans ((t.route.le (Nat.zero_le _) le_rfl).trans bound)
  have e2 := ((show Track X f (M+1) by rw [next];exact w.frame).trim before e1).extend after
  change Path X Y ∧ Armed Y _ _ _ _ _
  refine ⟨p,t,e2,e0,l,⟨w.valid.trans p,?_,t.route.edge _ ?_⟩,by omega⟩
  · rw [k,u];exact lastLine _ _
  rw [later (by have:=t.large;omega)]
  have := t.large;omega

def next (w : Web d h a) (l : a<d) : Web d h (a+1) := by
  let Z := armed w.rows w.right a
  have z := (arm w.ready l).1
  have s := (arm w.ready l).2
  let q := s.shifted
  let v := Armed.widened Z w.right a
  let y := v (spread (a+1) M)
  let Y := (expand Z 2).take y
  have sub : Y <+: expand Z 2 := List.take_prefix _ _
  have e : Y.length=y := by unfold Y;rw [List.length_take,min_eq_left q.endAt]
  have p : Path w.rows Y := z.trans (s.block.reaches.trans (Path.ofPrefix sub))
  have kept : v 0=w.right 0 := if_pos (by omega)
  have b : w.right 0≤y := by rw [←kept];exact q.route.le (Nat.zero_le _) le_rfl
  have old : w.right 0≤w.rows.length := (w.ready.route.le (Nat.zero_le _) le_rfl).trans
    w.ready.stop.le
  have g := w.gap
  have o : fence d h <+: w.rows.dropLast := by
    rw [List.dropLast_eq_take];exact List.prefix_take_iff.mpr ⟨w.has,by omega⟩
  have j : Z.dropLast=w.rows.dropLast := List.dropLast_concat
  refine ⟨Y,w.left,v,⟨q.trim le_rfl q.large e.ge
    (fun i l b => (lineInitial sub (b.trans e.ge) l).symm),w.ready.valid.trans p,e.symm⟩,
    w.path.trans p,?_,by rw [kept];exact g⟩
  apply List.prefix_take_iff.mpr
  rw [←j] at o
  exact ⟨o.trans s.block.retained,g.le.trans b⟩

def atBand (d h : ℕ) : (a : ℕ) → a≤d → Web d h a
  | 0, _ => start d h
  | a+1, l => (atBand d h a (by omega)).next l
end Web

#print axioms Web.next
#print axioms Web.atBand
end YNext.Book
