import PanelGrow.Growth

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

theorem Scan.side (d : Scan A s r k t) (j : A.N) :
    Moves.side A k (nxt A s) j=part A k s t (center A r) j := by
  rw [Moves.side,d.row,part,(cell_pad _ _ _ _ _ d).1,d.work.central.qeq]

namespace Growth
variable (g : Growth A s r k t)
local notation "N" => countNew A k s
local notation "Y" => familyTable A k s
local notation "V" => result A k s t
local notation "B" => φ A k (nxt A s)
include g

theorem base : Agrees A t V (nxt A t) :=
  chain_base g.scan.got.out.2.2.canonical _ _

theorem inFirst (h : i≤N) : Exit A (boards A k s t i) (member A k s i)
    (boards A k s t (i+1)) := by
  rw [g.scan.board_next]
  exact (g.lift h).writes

theorem norm : Normalize A V := (g.inFirst le_rfl).stamp.norm

theorem initial : edge A V (tip A t) B := by
  have f := g.inFirst (zero_bound A N)
  have q := f.tack.last
  have t0 := chain_agrees A t Y (0+1) (N+1) g.scan.got.out.2.2.canonical
    (add_le_add_left (zero_bound _ _) _)
  have r : boards A k s t 0=t := chain_zero _ _ _
  rw [r] at q
  have z : nxt A t<nxt A t+(0+1) := by rw [zero_add];exact lt_succ.mpr le_rfl
  rw [←g.scan.got.endLine]
  exact (t0.common z).edges q le_rfl

theorem tip_eq : tip A V=B+N :=
  (chain_address g.scan.got.out.2.2.canonical _ _).trans
    (congrArg (·+N) g.scan.got.endLine)

theorem marks (h : i≤N) :
    on A V (B+i) ∧ slot A V (B+i)=slot A t (pivot A (member A k s i)) ∧
    ¬start A V (B+i) ∧
    (hot A V (B+i) ↔ slot A t (center A (member A k s i))=0) ∧
    (hot A V (B+i) → rho A V (B+i)=center A (member A k s i)) := by
  have d := g.scan
  have p := d.got.out
  have a := g.inFirst h
  have c : nxt A (boards A k s t i)=B+i := (chain_at p.2.2.canonical _ _).trans
    (congrArg (·+i) d.got.endLine)
  have u : Identical A (boards A k s t (i+1)) V (B+i) := by
    rw [←d.got.endLine]
    exact chain_query p.2.2.canonical (lt_succ.mpr h)
  rw [←c] at u ⊢
  have v := a.stamp.installed
  have b := d.center_edge h
  have l := (chain_existing p b.left Y i).slot b.left
  have r := (chain_existing p b.right Y i).slot b.right
  refine ⟨u.on.mp v,(u.slot v).symm.trans (a.slot_eq.trans l.symm),
    mt (u.start v).mpr a.cont,(u.hot v).symm.trans (a.burns.trans ?_),?_⟩
  · rw [r]
  intro t0
  exact (u.rho v ((u.hot v).mpr t0)).symm.trans (a.fires ((u.hot v).mpr t0))

theorem before : hot A (shortStep A s r) (nxt A s) ∧
    rho A (shortStep A s r) (nxt A s)=center A r :=
  let h := g.old.writes.burns.mpr g.red
  ⟨h,g.old.writes.fires h⟩

theorem amount : width A k (shortStep A s r) V (nxt A s)=N := by
  have e := g.old.work.central
  rw [width_hot g.before.1,g.before.2,midLen,
    g.scan.got.change g.old.writes.tack.early g.base g.live.1.stem
      e.right ((zero_bound _ _).trans_lt e.lt)]
  exact g.scan.size.symm

theorem slot_side (l : j≤N+1) :
    slot A V (side A k (nxt A s) j)=slot A t (part A k s t (center A r) j) := by
  have a := g.scan
  have d := a.work.central
  have b := a.got.arc d.right ((zero_bound _ _).trans_lt d.lt)
  rw [a.size] at l
  have h := b.marked l
  rw [a.side]
  exact ((g.base.before _ (a.got.out.1.stem.below h)).slot h).symm

#print axioms marks
#print axioms amount
end Growth

end
end GapStudy.ThreeSort.Local.Arith.Moves
