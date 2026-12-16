import KPLevels.OldPayload

/-! Choose the first constructible real naming each old ordinal.
The resulting order is well-founded for all admitted families,
including those with parameters outside the old head. -/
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
variable {p q : O (H G)} {I E : B.F} {x y : B.R}

def OrdinalName (G : Ground B) (i : O (H G)) :=
  G.Least (fun x => Payload G x (obj (H G) i))

theorem ordinal_name (G : Ground B) (i : O (H G)) : ∃! x, OrdinalName G i x :=
  G.select (payload_low (realId B) (literal (obj _ i))) (old_payload _)

theorem OrdinalName.only (m : OrdinalName G p x) (n : OrdinalName G p y) : x=y :=
  (ordinal_name _ _).unique m n

theorem OrdinalName.single (m : OrdinalName G p x) (n : OrdinalName G q x) : p=q :=
  obj_inj _ (m.2.1.single n.2.1)

theorem ordinal_low {p : X → O (H G)} {x : X → B.R}
    (k : VisibleO G Γ p) (u : Term Γ.real x) :
    Simple Γ (fun w => OrdinalName G (p w) (x w)) := by
  unfold OrdinalName
  refine G.select_def (P:=fun w z => Payload G z (obj (H G) (p w))) u ?_
  intro Y Δ π m y t
  exact payload_low t (ord_comp k m)

structure OldClock (G : Ground B) (I E : B.F) : Prop where
  dom : ∀x, B.upper x I ↔ ∃i, OrdinalName G i x
  cmp : ∀ ⦃i j x y⦄, OrdinalName G i x → OrdinalName G j y → (G.edge E x y ↔ i<j)

theorem old_clock (G : Ground B) : ∃ I E, OldClock G I E := by
  let R := fun x y => ∃ i j, OrdinalName G i x ∧ OrdinalName G j y ∧ i<j
  have d : Local.Unary (M:=B) (fun x => ∃i, OrdinalName G i x) := by
    intro X Γ x t
    exact exOrd (G:=G) fun _ m _ l => ordinal_low l (m.real t)
  have f : Local.Binary (M:=B) R := by
    intro X Γ x y m n
    unfold R
    refine exOrd (G:=G) ?_
    intro Y Δ π k i u
    refine exOrd (G:=G) ?_
    intro Z Θ ρ j q v
    have h := k.trans j
    exact (ordinal_low (ord_comp u j) (h.real m)).and
      ((ordinal_low v (h.real n)).and (lt_low (ord_comp u j) v))
  obtain ⟨I,h⟩ := unary_family (P:=fun x => ∃i, OrdinalName G i x) G.low d
  obtain ⟨E,k⟩ := binary_family (E:=R) G f
  refine ⟨I,E,h,?_⟩
  intro i j x y p q
  refine (k _ _).trans ?_
  constructor
  · rintro ⟨n,m,a,b,e⟩
    rwa [p.single a,q.single b]
  exact fun h => ⟨_,_,p,q,h⟩

theorem OldClock.valid (s : OldClock G I E) : RealClock.Clock G I E := by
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
  let P := fun i => ∃x, OrdinalName G i x ∧ B.upper x F
  have h : ∀ {X : Type} {Γ : Ctx B X} (i : X → O (H G)), VisibleO G Γ i →
      Simple Γ (fun y => P (i y)) := by
    intro X Γ i l
    refine Local.exR ?_
    intro Y Δ π k y t
    exact (ordinal_low (ord_comp l k) t).and (Simple.elem t (Term.const _))
  obtain ⟨i,l⟩ := (s.dom _).mp u
  obtain ⟨j,⟨y,p,h0⟩,m⟩ := least_old (R:=P) h ⟨i,_,l,v⟩
  refine ⟨_,(s.dom _).mpr ⟨_,p⟩,h0,?_⟩
  intro z w k f
  obtain ⟨_,r⟩ := (s.dom _).mp w
  exact m _ ((s.cmp r p).mp k) ⟨_,r,f⟩

#print axioms OldClock.valid
end
end GapStudy.GapNext.Rich
