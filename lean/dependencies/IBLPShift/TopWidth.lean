import IBLPShift.Run

/-! Finite top capacity of a block. No stars in the last medium row
add a point if all its source edges remain adjacent. This is proved
from the actual readout, including the scan over hidden rows. -/
namespace IBLP.Shift
open WF030
variable {X Y : Diagram} {T : List Nat} {x y z n v a b i j : Nat} {k : Block}

theorem Road.each (d : Road X x T y) (l : i≤T.length) :
    Qedge X (pathAt x T y i) (pathAt x T y (i+1)) := by
  induction d generalizing i with
  | last p => rw [show i=0 by simpa using l];exact p
  | @more T c v h q ih =>
    rw [List.length_append,List.length_singleton] at l
    rcases Nat.eq_or_lt_of_le l with e|e
    · subst i
      rw [pathRight x v c 0 T [],pathRight x v c 1 T []];exact q
    have r := ih (i:=i) (by omega)
    rw [pathLeft (by omega : i≤T.length)]
    by_cases u : i<T.length
    · rw [pathLeft (by omega : i+1≤T.length)];exact r
    rw [show i=T.length by omega,pathRight x v c 0 T []]
    rw [show i=T.length by omega,pathEnd] at r
    exact r

theorem no_padding (A : Nat → Nat) (g : Slots) (f : ∀ i, i<n → g i=[]) :
    (band A g n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bandSucc,List.length_append,ih (fun i l => f _ (by omega)),
      f _ (Nat.lt_succ_self _),List.length_singleton]

namespace AtBlock
variable (h : AtBlock k)
include h

theorem no_widen (p : k.InScan v (k.row v))
    (up : (k.row v).pivot<k.A)
    (steps : ∀ x y b, Cell (k.row v) x y b → Qedge k.X x y) :
    (k.full v).count=(k.row v).count := by
  have n : ∀ i, i<(k.basic v).count → k.strips v i=[] := by
    intro i r
    rw [p.map.count] at r
    rw [p.strip r]
    by_cases q : i+1<(k.row v).count
    · have w := Cell.atIndex (r:=k.row v) q
      have l := Nat.lt_of_le_of_lt (w.le p.shape.toShape) up
      have g := steps _ _ _ w
      have t := g.lt
      have s := h.src_room
      have m : k.A≤k.P := h.ctrl.minimum
      have e : Qedge (out k) (k.φ ((k.row v).atN i)) (k.φ ((k.row v).atN (i+1))) := by
        rw [h.old _ (by omega),h.old _ l]
        exact (g.initial (List.dropLast_prefix k.X) (by rw [List.length_dropLast];omega)).lift h.retained
      rcases h.fill_or_empty p w with a|a
      · exact a
      exact a.trans e.inner
    rw [show i=(k.row v).count-1 by omega,p.finalEmpty]
  have g := h.compatible p
  rw [← g.sh.leftLen,g.left,no_padding _ _ n,p.map.count]

theorem last_size (p : k.InScan v (k.row v)) (vlast : v+1=k.X.length)
    (mid : (k.row v).count=(k.row v).period)
    (up : (k.row v).pivot<k.A)
    (steps : ∀ x y b, Cell (k.row v) x y b → Qedge k.X x y) :
    let r := active (out k)
    r.count=r.period ∧ r.count=(k.row v).count+(k.pad v).length := by
  have e := h.compatible p
  have a := h.actual_family p.lo p.hi e.largeOut
  have w : (k.full v).count=(k.full v).period :=
    e.same.mpr (by rw [p.map.count,p.map.per,mid])
  have l : (out k).length=k.φ v+(k.pad v).length := by
    have u := h.frontLength (Nat.le_succ_of_le p.lo)
    have s := h.step p.lo
    rw [out,←h.finish,show k.X.length-1=v by omega,Block.done]
    rw [←u] at s;exact Nat.succ.inj s
  dsimp only
  rw [← activeLine,l,h.at_out p.lo p.hi (Nat.le_refl _)]
  exact ⟨a.mid w,(a.count (Nat.le_refl _)).trans
    (congrArg (·+(k.pad v).length) (h.no_widen p up steps))⟩

end AtBlock

theorem ThreeRun.central (r : ThreeRun X a b) (e : Qedge X x a) (n : Nat) :
    (inner (expand X (n+1)) x (site X n b)).length=n+1 := by
  have a' := r.atBlock n
  have pr : X.dropLast <+: expand X (n+1) := a'.retained
  have l : b<X.length := r.pivot ▸ r.frame.room
  have u := r.edge.lt
  have c := (e.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).lift pr
  have d := (r.edge.initial (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)).lift pr
  have f : ∃ U, Road (expand X (n+1)) x U (site X n b) ∧ U.length=n+1 := by
    suffices g : ∀ i, i≤n → ∃ U, Road (expand X (n+1)) x U (site X i b) ∧ U.length=i+1 from
      g n (Nat.le_refl _)
    intro i j
    induction i with
    | zero => exact ⟨[a],(Road.last c).more d,rfl⟩
    | succ i ih =>
      obtain ⟨U,g,h⟩ := ih (by omega)
      exact ⟨_,g.more (r.run (by omega)),by rw [List.length_append,h,List.length_singleton]⟩
  obtain ⟨U,g,h⟩ := f
  rw [inner,g.inside_eq (Nat.le_refl _),h]

end IBLP.Shift
