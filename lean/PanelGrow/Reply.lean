import PanelGrow.Block

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! Complete assembly of a growing reply, at every internal
family index. The original prefix supplier is preserved literally. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}
namespace Growth
variable (g : Growth A s r k t)
local notation "N" => countNew A k s
local notation "X" => shortStep A s r
local notation "V" => result A k s t
local notation "B" => φ A k (nxt A s)
include g

theorem icon : Icon A X V (nxt A s) B := by
  have z := g.marks (zero_bound _ _)
  rw [add_zero] at z
  exact ⟨z.1,z.2.1.trans (g.scan.slot_eq.trans g.old.writes.slot_eq.symm),
    iff_of_false z.2.2.1 g.old.writes.cont⟩

theorem run : RunHot A k X V (nxt A s) := by
  rw [RunHot_iff,g.amount]
  refine ⟨.inr rfl,fun _ h => (g.marks h).1,?_,?_,?_⟩
  · intro i _ h
    have m := g.marks h
    rw [g.slot_side (h.trans le_self_add),m.2.1,member,(g.scan.steps h).1]
    exact ⟨m.2.2.1,rfl⟩
  · intro i h
    rw [(g.marks h).2.2.2.1,g.slot_side (add_le_add_left h _),member,(g.scan.steps h).2]
  intro i h q
  rw [(g.marks h).2.2.2.2 q]
  refine ⟨fun _ => ?_,?_⟩
  · rw [g.scan.side,member,(g.scan.steps h).2]
  intro z
  rw [z,g.scan.final_center,g.before.2]

theorem reply (h : Gate A k X) : Reply A X k V := by
  have d := g.old.writes
  refine g.scan.got.reassemble d.tack g.base g.initial g.icon g.old.attached g.live h ?_
    (by rw [g.amount];exact g.tip_eq) (fun _ => g.run) (fun c => (c g.before.1).elim)
  rw [d.stamp.rows,pile,append_size]
  exact g.table

theorem step (h : Gate A k X) (p : Supply A k X w) (l : LowCopy A k s w t) :
    Step A X k w V :=
  g.scan.got.finish g.base l p g.norm (g.reply h)

theorem last_red :
    slot A (boards A k s t N) (center A (member A k s N))=0 := by
  have a := g.scan
  have w := a.work.central.right
  rw [a.final_center]
  have n := (a.got.icon w).marked
  exact ((chain_existing a.got.out n _ _).slot n).symm.trans ((a.got.icon w).slot.trans g.red)

theorem terminal : Liftable A (boards A k s t N) (member A k s N) ∧
    slot A (boards A k s t N) (center A (member A k s N))=0 ∧
    V=shortStep A (boards A k s t N) (member A k s N) :=
  ⟨g.lift le_rfl,g.last_red,g.scan.board_next _⟩

#print axioms step
#print axioms terminal
end Growth

theorem Liftable.receive (d : Liftable A s r) (a : slot A s (center A r)=0)
    (h : Gate A k (shortStep A s r)) (p : Receipt A s k t) (b0 : Blue A s k t) :
    Growth A s r k t :=
  ⟨d,a,d.work.scan d.writes.tack d.attached h p b0 (d.writes.content d.work.form.1)⟩

theorem Work.receive (d : Work A s r) (a : slot A s (center A r)≠0)
    (h : Gate A k (shortStep A s r)) (p : Receipt A s k t) (b0 : Blue A s k t) :
    Scan A s r k t :=
  let z := d.writes p.src
  d.scan z.tack (d.silent p.src a).ready h p b0 (z.content d.form.1)

#print axioms Liftable.receive
#print axioms Work.receive

end
end GapStudy.ThreeSort.Local.Arith.Moves
