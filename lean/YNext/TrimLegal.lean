import YNext.TrimCase

/-! A numerical projection and the endpoint rule suffice for all
marker constraints. The third coordinate only increases when the
endpoint is changed. -/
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

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


namespace Cut
variable (c : Cut m s d)
include c

theorem change (v : listed d i) : EndCase (sheet s) (sheet d) i (stamp m s i) (stamp m d i) := by
  rcases (c.prune.bounds _ v).eq_or_lt with p|p
  · exact p.symm ▸ c.last
  have a := (c.prune.common.before i p).symm
  exact .inl ⟨a.start v,a.slot v,c.keep _ v p⟩

theorem node (a : Lawful m s) (v : listed d i) : PointOK m d i := by
  obtain ⟨u,b⟩ := a.node _ (c.prune.sub v)
  rcases c.change v with ⟨o,h,e⟩|⟨_,t,f,⟨_,_,m⟩|⟨g,_,l,_⟩⟩
  · rw [PointOK,e,h,o];exact ⟨u,b⟩
  · exact ⟨.inl ⟨f,t⟩,fun _ => m⟩
  exact ⟨.inl ⟨f,t⟩,fun q => (l.ne' (q.resolve_right g)).elim⟩

theorem line (a : Lawful m s) (v : edge B.A (sheet d) i j) : LineOK m d i j := by
  have n := a.edge _ _ (c.prune.step v)
  have e := c.keep i v.left (v.lt.trans_le (c.prune.bounds _ v.right))
  rw [LineOK,e]
  rcases c.change v.right with ⟨o,_,u⟩|⟨_,_,t,⟨b,r,_⟩|⟨g,f,_,l⟩⟩
  · rw [u,o];exact n
  · exact ⟨fun _ => (Moment.owner_le (a.advance (c.prune.step v)).le).trans_lt r,
      fun h => (h b).elim⟩
  exact ⟨fun h => (g h).elim,fun _ => (n.2 f).promote l t⟩

theorem old_hot (a : Lawful m s) (v : listed d i) (z : hot B.A (sheet d) i) :
    hot B.A (sheet s) i ∧ closed B.A (sheet s) (rho B.A (sheet d) i) i := by
  rcases (c.prune.bounds _ v).eq_or_lt with e|l
  · exact e.symm ▸ c.prune.tail.pending (e ▸ z)
  have h := (c.prune.common.before _ l).symm
  have b := (h.hot v).mp z
  rw [h.rho v z]
  exact ⟨b,(a.route.link _ (c.prune.sub v) b).stack⟩

theorem link (a : Lawful m s) (v : listed d i) (z : hot B.A (sheet d) i) :
    LinkOK m d i := by
  have u := c.prune.sub v
  have b := c.prune.bounds _ v
  have t := (c.change v).active z
  have r := c.prune.route a.route
  have l := r.link i v z
  have l' := a.link i u (c.old_hot a v z).1
  have he := (c.prune.common.before _ (l.eLt.trans_le b)).symm.start l.source.right
  have e₀ : e B.A (sheet d) i=e B.A (sheet s) i := by rw [e,c.prune.raw]
  have p₀ : p B.A (sheet d) i=p B.A (sheet s) i := by rw [p,c.prune.raw]
  have ue := (c.keep _ l.source.right (l.eLt.trans_le b)).trans (congrArg _ e₀)
  have up := (c.keep _ l.source.left (l.pLt.trans_le b)).trans (congrArg _ p₀)
  constructor
  · rw [he,e₀];exact l'.cont
  · rw [ue,t];exact l'.early
  · rw [up,t];exact l'.band
  · rw [up,t];exact l'.slot
  · rw [up,t];exact l'.red
  intro j g
  have q := (l.dest r)
  have y := (c.prune.common.before _ (g.lt.trans_le (c.prune.bounds _ g.right))).symm
  rw [c.keep _ q.1 (q.2.2.2.2.trans_le b),y.rho v z]
  exact (l'.child _ (c.prune.step g)).trans (c.change g.right).mono

theorem lawful (a : Lawful m s) : Lawful m d :=
  ⟨c.framed,c.prune.live a.live,c.normal,fun _ h => c.node a h,fun _ _ h => c.line a h,
    fun _ h z => c.link a h z⟩

#print axioms lawful
end Cut
end
end YNext.Inside.Language
