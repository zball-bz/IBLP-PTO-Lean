import YNext.Snapshots
import YNext.FastWords

attribute [local csimp] YNext.Fast.root_eq YNext.Fast.child_eq

/-! The child operator on displayed diagrams is a concrete function.
In the successor case it drops a row. In the limit case it selects
the active physical guard prefix and uses the original scan. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open YNext.Tower
variable {P Q : Panel} {p : Deal}

namespace Panel
def clip (P : Panel) (p : Deal) :=
  P.out.take (P.col p.last (p.point (p.srcShape p.last)))

theorem start_at (P : Panel) (p : Deal) (v : p.word=P.term.val) (d : p.depth=P.depth)
    (h : p.cap=P.cap) : Panels.Start p P (P.clip p) := by
  have shown : Full P.out p.old P.col p.depth p.cap (p.last+1) := by
    rw [←p.len,Deal.old,v,d,h]
    exact P.shown
  obtain ⟨X,b,a⟩ := p.clip shown (P.valid.trans (Path.ofPrefix P.pre))
  have e := List.prefix_iff_eq_take.mp b
  rw [a.endAt] at e
  unfold clip
  rw [←e]
  exact ⟨a,v,d,h,b⟩

def Paid (P : Panel) := Numeric.findBadRoot P.term.val.values P.term.val.legal (size P.term-1)

theorem empty_size (P : Panel) (e : P.Paid=none) (m : ℕ) :
    size (child P.term m)=size P.term-1 := by
  change (Numeric.expandValues _ _ m).length=_
  rw [Numeric.expandValues_of_no_parent _ _ _ ((Numeric.findBadRoot_none_iff _ _ _).mp e),
       List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]

def tail (P : Panel) (e : P.Paid=none) (ne : 0<size P.term) (m : ℕ) : Panel where
  term := child P.term m
  diagram := P.diagram.dropLast
  depth := P.depth
  cap := P.cap
  col := P.col
  valid := P.valid.trans (Path.ofPrefix (List.dropLast_prefix _))
  shallow := Shallow.expand P.shallow m
  good := by
    rw [P.empty_size e]
    exact (retained P.term.val m).law (P.good.short (Nat.sub_le _ _))
  draw := by
    have v := P.good
    have w := P.draw
    have l : size P.term=size P.term-1+1 := by omega
    rw [l] at v w
    rw [P.empty_size e]
    exact (retained P.term.val m).draw (shrink v w).1

theorem part_tail (e : P.Paid=none) (ne : 0<size P.term)
    (l : j<size P.term-1) (m : ℕ) :
    (P.tail e ne m).part j=P.part j := by
  have b : P.finish j≤P.diagram.dropLast.length := by
    rw [List.length_dropLast]
    have u := (P.rise l (by omega)).trans_le (P.lim (by omega))
    omega
  have a := (retained P.term.val m).at_col (d:=P.depth) (h:=P.cap) l
  have w : (P.tail e ne m).finish j=P.finish j := by
    change P.col j (tip (shape (Tower.native (Numeric.expand P.term.val m)) P.depth P.cap j)
      (P.depth+1))=_
    rw [←a];rfl
  rw [part,w]
  exact take_same (List.dropLast_prefix _) b

theorem tail_ext (e : P.Paid=none) (ne : 0<size P.term) (m : ℕ) :
    (P.tail e ne m).Extends P := by
  refine ⟨?_,?_⟩
  · change (child P.term m).val.values <+: P.term.val.values
    have a := old P.term m
    have f : P.term.val.values.dropLast.length=(child P.term m).val.values.length :=
      List.length_dropLast.trans (P.empty_size e m).symm
    rw [←a.eq_of_length f]
    exact List.dropLast_prefix _
  intro j l
  apply part_tail e ne _ m
  change j<size (child P.term m) at l
  rwa [P.empty_size e] at l

def next (P : Panel) (ne : P.term.val.values≠[]) : Family P := by
  have z : 0<size P.term := List.length_pos_iff.mpr ne
  match e : P.Paid with
  | none =>
    refine ⟨P.tail e z,fun _ => rfl,?_,?_,fun m _ l => part_tail e z l m⟩
    · intro m
      have a := tail_ext e z m
      rcases pathCases (Path.ofPrefix a.prefix_out) with eq|h
      · have q := YCompare.lower_child ne m
        have r := a.strict (fun l => q.ne (congrArg rho l))
        exact (r.ne (congrArg Shift.R eq.symm)).elim
      exact h
    intro i j l
    refine ⟨nested _ l,?_⟩
    intro t u
    change t<size (child P.term i) at u
    rw [P.empty_size e] at u
    rw [part_tail e z u,part_tail e z u]
  | some ⟨k,t,x⟩ =>
    have u : k<P.depth+1 :=
      Shallow.bound P.shallow (Nat.sub_lt z (Nat.succ_pos 0)) (Numeric.findBadRoot_sound _ _ _ e).2
    let q : Deal := ⟨P.term.val,P.depth,P.cap,k,t,x,e,Nat.le_of_lt_succ u,P.good.bound⟩
    exact (P.start_at q rfl rfl rfl).family

end Panel

namespace Family
variable (p : Family P)
theorem retains (q : Q.Extends P) (e : Q.term≠P.term) (m : ℕ) : Q.Extends (p.run m) := by
  have h := q.smaller e
  refine ⟨?_,?_⟩
  · rw [p.term]
    apply List.IsPrefix.trans _ (old P.term m)
    rw [List.dropLast_eq_take]
    exact List.prefix_take_iff.mpr ⟨q.words,Nat.le_sub_one_of_lt h⟩
  intro j l
  exact (q.saved _ l).trans (p.oldPart _ _ (by omega)).symm

theorem decreases (n : ℕ) : Shift.R (p.run n).out<Shift.R P.out :=
  des_lt P.sound (p.strict n)
end Family
#print axioms Panel.next
#print axioms Family.retains
end YNext.Book
