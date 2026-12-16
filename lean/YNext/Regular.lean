import YNext.Extended
import YNext.Ports

/-! A parent-chain theorem for arbitrary rows of the actual I[0][3][0]
tree. All hypotheses and conclusions use the original IBLP030 data. -/
namespace YNext
open IBLP IBLP.Shift IBLP.WF030

variable {X Y : Diagram} {r : Line} {i j x y z b : ℕ}

structure Regular (X : Diagram) (r : Line) (i : ℕ) : Prop where
  row : line X i = r
  site : Site X i
  sh : Shape r i
  kind : Kind r
  front : Track X r.atN r.count
  filled : ∀ x ∈ r.pts, Under X x i

namespace Regular

theorem of_path (p : Path D X) (h : Site X i) : Regular X (line X i) i := by
  let r := line X i
  let Y := X.take (i-1)
  have hi := h.2
  have lo := h.1
  have yl : Y.length+1=i := by unfold Y;rw [List.length_take];omega
  have pref : Y <+: X := List.take_prefix _ _
  have q : Y++[r] <+: X := by
    unfold Y r
    rw [line,List.getElem?_eq_getElem (by omega),Option.getD_some,List.take_append_getElem]
    exact List.take_prefix _ _
  have known : Board.Attached Y r := sound030Route.2 Y r (p.trans (Path.ofPrefix q))
  have sh : Shape r i := (sound030.ofPath p).rows i lo hi
  have old : ∀ x, 0<x → x< i → line X x=line Y x :=
    fun _ a l => lineInitial pref (by omega) a
  have par : Qedge X r.father i := ⟨sh.left,hi,rfl⟩
  refine ⟨rfl,h,sh,(clean p i lo hi).1,?_,?_⟩
  · refine ⟨?_⟩
    intro j l
    change j<r.count at l
    have len := sh.sum
    have pos := sh.pos
    have e : r.atN j < r.atN (j+1) := sh.strictly (Nat.lt_succ_self j) (by omega)
    change Qedge X (r.atN j) (r.atN (j+1))
    refine ⟨e,(sh.bounded (r.idxMem (by omega))).trans hi,?_⟩
    rcases Nat.eq_or_lt_of_le (show j+1≤r.count from l) with eq|lt
    · rw [show j=r.count-1 by omega, Nat.sub_add_cancel (by omega)]
      rcases Nat.eq_or_lt_of_le pos with one|many
      · rw [show r.count=r.pts.length-1 by omega,sh.final]
        change r.father=_
        rw [Line.father,show r.pts.length-2=r.pts.length-1-1 by omega]
      rw [old (r.atN r.count) (by rw [eq] at e;omega) (sh.beforeEnd (by omega))]
      exact known.2.1 many
    rw [old (r.atN (j+1)) (by omega) (sh.beforeEnd (by omega))]
    exact known.1 j lt
  · intro x m
    rcases (sh.bounded m).eq_or_lt with eq|lt
    · rw [eq];exact .refl
    apply known.2.2 x m (by omega) (fun z => Under X z i) (.one par)
    intro y a b u
    have s := (sound030.ofPath p).rows y a (by omega)
    rw [←old y a (by omega)]
    exact (Under.one (show Qedge X (line X y).father y from
      ⟨s.left,by omega,rfl⟩)).trans u

theorem cell (a : Regular X r i) (c : Cell r x y b) : Qedge X x y := by
  obtain ⟨j,l,rfl,rfl,_⟩ := c
  exact a.front.edge _ (by omega)

theorem center (a : Regular X r i) : Qedge X r.pivot r.center := by
  have h := a.sh.posCount
  have e := a.front.edge (r.count-1) (by omega)
  rw [Nat.sub_add_cancel h] at e
  exact e

theorem father (a : Regular X r i) : Qedge X r.father i :=
  ⟨a.sh.left,a.site.2,by rw [a.row]⟩

theorem older (a : Regular X r i) (m : x ∈ r.pts) (l : x< i) :
    Under X x r.father := (a.filled _ m).pop a.father l

theorem last_cell (a : Regular X r i) (l : 1<r.count) :
    Qedge X (r.atN (r.count-2)) r.pivot := by
  have h := a.front.edge (r.count-2) (by omega)
  rw [show r.count-2+1=r.count-1 by omega] at h
  exact h

end Regular

#print axioms Regular.of_path
#print axioms Regular.cell
#print axioms Regular.older
end YNext
