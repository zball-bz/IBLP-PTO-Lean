import KPLevels.PhaseKey

/-! Arbitrary fixed finite vectors of old ordinal coordinates
are visible to low three-sorted formulas. -/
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

abbrev Moment (G : Ground B) (k : ℕ) := Phase (H G) k
abbrev Seen (G : Ground B) (Γ : Ctx B X) (p : X → Moment G k) :=
  TermPhase (H G) (available G Γ) p

theorem vector {P : X → (Fin k → O (H G)) → Prop}
    (d : ∀ {Y : Type} {Δ : Ctx B Y} (π : Y → X), Map Δ Γ π →
      ∀ v : Y → Fin k → O (H G), (∀j, VisibleO G Δ (fun y => v y j)) →
        Simple Δ (fun y => P (π y) (v y))) :
    Simple Γ (fun x => ∃v, P x v) := by
  induction k generalizing X with
  | zero =>
    refine (d id (Map.refl _) (fun _ => Fin.elim0) (fun j => Fin.elim0 j)).congr ?_
    exact fun x => ⟨fun h => ⟨_,h⟩,fun ⟨v,h⟩ =>
      Subsingleton.elim v (Fin.elim0 : Fin 0 → O (H G)) ▸ h⟩
  | succ k ih =>
    have f : Simple Γ (fun x => ∃i, ∃v, P x (Fin.cons i v)) := by
      refine exOrd (G:=G) ?_
      intro Y Δ π m i h
      refine ih ?_
      intro Z Θ ρ n v l
      refine d _ (m.trans n) (fun z => Fin.cons (i (ρ z)) (v z)) ?_
      intro j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero];exact ord_comp h n
      | succ j => simp only [Fin.cons_succ];exact l _
    refine f.congr ?_
    intro x
    exact ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,fun ⟨v,h⟩ =>
      ⟨v 0,Fin.tail v,by simpa only [Fin.cons_self_tail] using h⟩⟩

theorem some_time {P : X → Moment G k → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ i, Seen G Δ i → Simple Δ (fun y => P (π y) (i y))) :
    Simple Γ (fun x => ∃ i, P x i) := by
  have a : Simple Γ (fun x => ∃ n : Reduct.Num (V G), ∃ j : Fin (k+1) → O (H G),
      ∃ r t, P x (toLex (toLex (n,toLex j),toLex (r,t)))) := by
    refine exNum ?_
    intro Y Δ π m n h
    refine vector ?_
    intro Z Θ ρ l j e
    refine exNum (G:=G) ?_
    intro U Λ σ u r v
    refine exNum (G:=G) ?_
    intro W Ψ τ q t w
    let s := m.trans (l.trans (u.trans q))
    exact d _ s _ ⟨known_term (carry h (l.trans (u.trans q))),fun i =>
      known_term (carry (e i) (u.trans q)),known_term (carry v q),known_term w⟩
  refine a.congr fun x => ⟨fun ⟨_,_,_,_,t⟩ => ⟨_,t⟩,?_⟩
  exact fun ⟨i,l⟩ => ⟨(ofLex (ofLex i).1).1,ofLex (ofLex (ofLex i).1).2,
    (ofLex (ofLex i).2).1,(ofLex (ofLex i).2).2,l⟩

theorem time_lt {p q : X → Moment G k} (a : Seen G Γ p) (b : Seen G Γ q) :
    Simple Γ (fun x => p x < q x) :=
  lower (G:=G) (Phases.lt_def a b)

def Name (G : Ground B) (p : Moment G k) :=
  G.Least (fun x => Payload G x (Phases.slot (H G) p))

theorem name_exists (G : Ground B) (p : Moment G k) : ∃! x, Name G p x :=
  G.select (payload_low (realId B) (literal _)) (old_payload _)

theorem Name.only {p : Moment G k} {x y : B.R} (a : Name G p x) (b : Name G p y) : x=y :=
  (name_exists _ _).unique a b

theorem Name.single {p q : Moment G k} {x : B.R} (a : Name G p x) (b : Name G q x) : p=q :=
  Phases.slot_inj _ _ (a.2.1.single b.2.1)

theorem point_low {x : X → B.R} {z : X → Item G}
    (t : Term Γ.real x) (l : Known G Γ z) :
    Simple Γ (fun u => G.Least (fun y => Payload G y (z u)) (x u)) :=
  G.select_def (P:=fun u y => Payload G y (z u)) t (fun _ m _ v => payload_low v (carry l m))

theorem name_low {p : X → Moment G k} {x : X → B.R}
    (v : Seen G Γ p) (h : Term Γ.real x) : Simple Γ (fun u => Name G (p u) (x u)) := by
  have f : Simple Γ (fun u => ∃z, Phases.slot (H G) (p u)=z ∧
      G.Least (fun y => Payload G y z) (x u)) := by
    refine exOld (G:=G) ?_
    intro Y Δ π m z l
    exact (lower (G:=G) (Phases.slot_def (i:=p∘π) (y:=z) (v.comp π (visible_map G m))
      (known_term l))).and (point_low (m.real h) l)
  exact f.congr fun _ => by simp [Name]

#print axioms some_time
#print axioms name_low
end Wide
end
end GapStudy.GapNext.Rich
