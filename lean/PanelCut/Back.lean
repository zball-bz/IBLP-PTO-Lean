import PanelCut.Hot

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The same input block and supplier work after projection.
On a retained hot edge the new tip is either the base or the very
same last member visited by the old path. -/
variable {A : World} {s t u v w x y z i j k r l n m : A.N}
namespace Prune
def warmBoard (A : World) (k u t : A.N) :=
  lower A t (φ A k (tip A u)+width A k u t (tip A u)) (φ A k (rho A u (tip A u)))

open scoped Classical in
def projected (A : World) (k u t : A.N) :=
  if hot A u (tip A u) then warmBoard A k u t else coldBoard A k u t

theorem coldBoard_def {Γ : Context} {k u t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ u) (h2 : Term Γ t) :
    Term Γ (fun A w => coldBoard A (k A w) (u A w) (t A w)) := by
  unfold coldBoard
  route_form

theorem warmBoard_def {Γ : Context} {k u t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ u) (h2 : Term Γ t) :
    Term Γ (fun A w => warmBoard A (k A w) (u A w) (t A w)) := by
  unfold warmBoard
  route_form

theorem projected_def {Γ : Context} {k u t : Value Γ} (a : Term Γ k) (b : Term Γ u) (c : Term Γ t) :
    Term Γ (fun A w => projected A (k A w) (u A w) (t A w)) :=
  if_def (hot_def b (tip_def b)) (warmBoard_def a b c) (coldBoard_def a b c)

variable (d : Prune A s u) (h : Step A s k w t) (g : Gate A k u) (b : Blue A s k t)
include d h g

theorem segment (z : hot A u (tip A u)) :
    Normalize A (warmBoard A k u t) ∧ Portion A k s t u (warmBoard A k u t) := by
  let i := tip A u
  let n := φ A k i+width A k u t i
  let y := φ A k (rho A u i)
  have p : Ray A t y y n := (d.newDest h.reply z).1
  have q := h.reply.out.1.stem
  have a := lower_prune q p.active.1 p.active.2.1 p
  have r := trim_correct q p.active.1 (slot A t n) (flag A t n) 1 y
  have e := endpoint_flag r.endAt
  have l : tip A (warmBoard A k u t)=n := r.tip
  exact ⟨r.canon,⟨d,h.reply,d.bounds _ g.cut,z,a,l,
    by rw [l];exact e.1,by rw [l];exact e.2,
    by rw [l];exact r.endAt.hot.mpr (pos_one A).ne',
    by rw [l];exact r.endAt.rho (pos_one A).ne'⟩⟩

include b
theorem warm (z : hot A u (tip A u)) : Projected A k u t w (warmBoard A k u t) := by
  obtain ⟨m,p⟩ := d.segment h g z
  exact d.collect h g b p.part m (p.endAt.trans (congrArg (_+·) (widths p.part.raw.symm)))
    p.image (fun _ => p.run) (fun e => (e z).elim)

theorem back : Projected A k u t w (projected A k u t) := by
  unfold projected
  split
  · next z => exact d.warm h g b z
  next z => exact d.cool h g b z

theorem determined {v} (a : Step A u k w v) : v=projected A k u t := a.unique (d.back h g b).step

#print axioms back
#print axioms determined
end Prune

end
end GapStudy.ThreeSort.Local.Arith.Moves
