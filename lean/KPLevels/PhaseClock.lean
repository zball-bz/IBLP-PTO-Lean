import KPLevels.PhaseRead

namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}
open Windowed NameEval NameEval.Schedule
namespace Wide
variable {k : ℕ}
attribute [local instance] ordNum

structure Clock (G : Ground B) (k : ℕ) (I E : B.F) : Prop where
  dom : ∀x, B.upper x I ↔ ∃i : Moment G k, Name G i x
  cmp : ∀ ⦃i j : Moment G k⦄ ⦃x y : B.R⦄, Name G i x → Name G j y → (G.edge E x y ↔ i < j)

theorem clock (G : Ground B) (k : ℕ) : ∃I E, Clock G k I E := by
  let R := fun x y => ∃ i j : Moment G k, Name G i x ∧ Name G j y ∧ i < j
  have d : Local.Unary (M:=B) (fun x => ∃ i : Moment G k, Name G i x) := by
    intro X Γ x t
    exact some_time (G:=G) fun _ m _ l => name_low l (m.real t)
  have f : Local.Binary (M:=B) R := by
    intro X Γ x y m n
    unfold R
    refine some_time (G:=G) ?_
    intro Y Δ π l i u
    refine some_time (G:=G) ?_
    intro Z Θ ρ j q v
    have h := l.trans j
    have w := u.comp ρ (visible_map G j)
    exact (name_low w (h.real m)).and ((name_low v (h.real n)).and (time_lt w v))
  obtain ⟨I,h⟩ := unary_family (P:=fun x => ∃ i : Moment G k, Name G i x) G.low d
  obtain ⟨E,v⟩ := binary_family (E:=R) G f
  refine ⟨I,E,h,?_⟩
  intro i j x y p q
  refine (v _ _).trans ?_
  constructor
  · rintro ⟨n,m,a,b,e⟩
    rwa [p.single a,q.single b]
  exact fun h => ⟨_,_,p,q,h⟩

theorem readable (G : Ground B) (F : B.F) (k : ℕ) :
    Phases.Recognized (H G) (k:=k) (fun i => ∃x, Name G i x ∧ B.upper x F) := by
  let P := fun z : Item G => ∃x, G.Least (fun y => Payload G y z) x ∧ B.upper x F
  have d : ∀ {Y} {Δ : Ctx B Y} (f : Y → Item G), Known G Δ f → Simple Δ (P ∘ f) := by
    intro Y Δ f l
    refine exR ?_
    intro X Γ π m x v
    exact (point_low v (carry l m)).and (Simple.elem v (.const _))
  obtain ⟨u,e⟩ := to_bound d
  intro X Γ i t
  have p : BoundedDef.Def (V G) Γ (fun z => ∃y : Item G,
      Phases.slot (H G) (i z)=y ∧ Mem (V G) y.val u) := by
    refine HullTriangle.exOld (H G) ?_
    intro Y Δ π m y h
    exact (Phases.slot_def (i:=i ∘ π) (y:=y) (t.comp π m) h).and
      (BoundedDef.Def.mem h (.const _))
  exact p.congr fun _ => by simp [e,P,Name]

theorem Clock.valid {I E : B.F} (s : Clock G k I E) : RealClock.Clock G I E := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x h v
    obtain ⟨_,t⟩ := (s.dom _).mp h
    exact lt_irrefl _ ((s.cmp t t).mp v)
  · intro x y z u v w a b
    obtain ⟨_,l⟩ := (s.dom _).mp u
    obtain ⟨_,m⟩ := (s.dom _).mp v
    obtain ⟨_,n⟩ := (s.dom _).mp w
    exact (s.cmp l n).mpr (((s.cmp l m).mp a).trans ((s.cmp m n).mp b))
  · intro x y u v
    obtain ⟨i,l⟩ := (s.dom _).mp u
    obtain ⟨j,m⟩ := (s.dom _).mp v
    rcases lt_trichotomy i j with h|rfl|h
    · exact .inl ((s.cmp l m).mpr h)
    · exact .inr (.inl (l.only m))
    exact .inr (.inr ((s.cmp m l).mpr h))
  rintro F ⟨x,u,v⟩
  obtain ⟨i,l⟩ := (s.dom _).mp u
  obtain ⟨j,⟨y,p,h0⟩,m⟩ :=
    Phases.least (H:=H G) (P:=fun i : Moment G k => ∃x, Name G i x ∧ B.upper x F)
      (readable G F k) ⟨i,_,l,v⟩
  refine ⟨_,(s.dom _).mpr ⟨_,p⟩,h0,?_⟩
  intro z w e f
  obtain ⟨_,r⟩ := (s.dom _).mp w
  exact m _ ((s.cmp r p).mp e) ⟨_,r,f⟩

#print axioms Clock.valid
end Wide
end
end GapStudy.GapNext.Rich
