import StrongUpper.OldUnion

/-! A numeric trace of any finite program is represented by an
old real. This statement does not identify all ambient reals with
old ones. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

variable {F : Script B m} {R : Table B m}

theorem External.clipped (h : External R) (i : Fin m) :
    Uniform B (clip R i) := fun _ _ r _ z => clip_known (h r) i z

theorem External.fixed (h : External R) : Uniform B (fun _ => R) :=
  fun _ _ r _ _ => h r

theorem deep_enough (h : Runs F R) (p : Expr B m) :
    ∃ c, Hull B c ∧ (∀ i, Reflect (clip R i) (F i) c) ∧ Reflect (fun _ => R) p c := by
  have a := Often.every (P:=fun i => Reflect (clip R i) (F i))
    (fun i => (F i).reflect (h.outer.clipped i))
  obtain ⟨c,b,d,e⟩ := (a.and (p.reflect h.outer.fixed)).use
  exact ⟨c,b,d,e⟩

theorem recovers_on (p : Expr B m) (h : Runs F R) :
    ∃ c, Hull B c ∧ ∃ f : EarlierRows B m, ∀ x, Domain c x →
      (p.eval R x ↔ p.read (Domain c) (fun i => Domain (f i)) x) := by
  obtain ⟨c,l,u,e⟩ := deep_enough h p
  obtain ⟨f,v⟩ := all_rows h l u
  exact ⟨c,l,f,fun _ a => (e _ _ l.omega a).symm.trans
    (p.agree (fun i z b => (v i z b).symm) a)⟩

theorem old_trace (p : Expr B m) (h : Runs F R) :
    ∃ d : B.O, Joint.Old.RealName B.H d ∧
      ∀ i : B.N, Mem B.rel (B.number i) d ↔ p.eval R (B.number i) := by
  obtain ⟨c,l,f,v⟩ := recovers_on p h
  have y : Unary B (fun z => p.read (Domain c) (fun i => Domain (f i)) z) := by
    intro Y Γ x t
    exact p.known (member_in c) (T:=fun _ i => Domain (f i))
      (fun _ _ _ _ i _ z => member z (object_const (f i))) t
  obtain ⟨d,e⟩ := y.separate B.ω
  refine ⟨d,fun _ t => ((e _).mp t).1,fun i => ?_⟩
  exact (e (B.number i)).trans ((and_iff_right (NatPlus.mem B.H i)).trans (v _ (l.tags i)).symm)

#print axioms old_trace
end
end GapStudy.GapNext.StrongUpper
