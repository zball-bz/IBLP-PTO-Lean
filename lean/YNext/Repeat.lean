import YNext.Move

/-! An inserted value agrees at every closed destination. Absence
of choice in the marker update follows by induction on the actual
output address. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}


theorem Mirrors.unique (a : Mirrors U V W) (b : Mirrors U V L) : W=L :=
  Moment.equal (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)
    (a.2.2.1.trans b.2.2.1.symm) (a.2.2.2.trans b.2.2.2.symm)

theorem Mirrors.trans {Q : Moment B (m+1)} (a : Mirrors U V W)
    (b : Mirrors Q L V) : Mirrors U L W :=
  ⟨a.1,a.2.1.trans b.2.1,a.2.2.1.trans b.2.2.1,a.2.2.2.trans b.2.2.2⟩

namespace Use
variable (a : Use m s k g d)
include a

theorem reply : Reply B.A (sheet s) k (sheet d) := a.step.reply

theorem ray (c : Ray B.A (sheet s) r r i) (l : base B.A k≤r)
    (p : 0<j) (h : j≤midLen B.A k (sheet s) (sheet d) r) :
    Mirrors (stamp m s i) (stamp m d (part B.A k (sheet s) (sheet d) r j))
      (stamp m d (φ B.A k i+j)) := by
  have f : Def B.H {Case.Val B} (fun i => Ray B.A (sheet s) r r i →
      Mirrors (stamp m s i) (stamp m d (part B.A k (sheet s) (sheet d) r j))
        (stamp m d (φ B.A k i+j))) := by
    have t := selfN B
    inside_form
  refine Case.strong _ f.forget ?_ _ c
  intro i ih b
  obtain ⟨n,z,u⟩ := b.active
  have y := a.reply.src.1.link i n z
  have v := a.reply.rayWidth b l
  have w := a.put i n v.1 z j p (h.trans_eq v.2.symm)
  rcases u.eq_or_lt with e|e
  · rwa [←e] at w
  have t := b.split a.reply.src.1 y.stack e
  have q := a.reply.rayWidth t l
  have o := y.stack.incoming a.reply.src.1
  rw [a.reply.partEq o q.1 (h.trans_eq q.2.symm)] at w
  exact w.trans (ih _ (o.lt.trans (y.dest a.reply.src.1).2.2.2.2) t)

theorem unique (b : Use m s k g f) : d=f := by
  have y := a.step.unique b.step
  apply a.legal.framed.uniq b.legal.framed y
  have p : Def B.H {Case.Val B} (fun i => listed d i → stamp m d i=stamp m f i) := by
    have t := selfN B
    inside_form
  apply Case.strong _ p.forget
  intro x ih m₀
  have k₀ : listed f x := by unfold listed;rw [←y];exact m₀
  rcases lt_or_ge x (φ B.A k (P B.A k)) with t|t
  · exact (a.low _ t m₀).trans (b.low _ t k₀).symm
  obtain ⟨i,j,n,l,w,rfl⟩ := a.reply.locate t m₀
  rcases (zero_bound B.A j).eq_or_lt with e|e
  · rw [←e,add_zero]
    exact (a.old _ n).trans (b.old _ n).symm
  have z : hot B.A (sheet s) i :=
    Classical.byContradiction fun h => e.not_ge (w.trans_eq (width_cold h))
  have c := a.put _ n l z _ e w
  have u := b.put _ n l z _ e (by rw [←y];exact w)
  rw [←y] at u
  have g₀ := (a.reply.src.1.link _ n z).dest a.reply.src.1
  rw [width_hot z] at w
  have r := a.reply.part_before g₀.1 g₀.2.1 w
  have j₀ := r.trans (a.reply.gate.strict g₀.1 n g₀.2.2.2.2)
  have o := (a.reply.arc g₀.1 g₀.2.1).marked (j:=j) (w.trans (add_right_more _ _ _))
  rw [ih _ (j₀.trans_le (add_right_more _ _ _)) o] at c
  exact c.unique u

#print axioms ray
#print axioms unique
end Use
end
end YNext.Inside.Language
