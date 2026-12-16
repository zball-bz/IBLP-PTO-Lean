import GapNext.RichTypes

/-! The numerical, ordinal and payload arguments of a phase can be quantified
without adding a single family quantifier. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}

open Reduct Thin Thin.HeadClock
noncomputable section
variable {G : Local.Ground B}

open NameEval NameEval.Schedule
abbrev Time (G : Local.Ground B) := Phase (H G) 0
abbrev Vis (G : Local.Ground B) (Γ : Ctx B X) (p : X → Time G) :=
  TermPhase (H G) (available G Γ) p
abbrev Obs (G : Local.Ground B) (Γ : Ctx B X) (f : X → Item G) :=
  BoundedDef.Term (available G Γ) (fun x => (f x).val)

theorem visible_map (G : Local.Ground B) (m : Map Δ Γ π) :
    BoundedDef.Map (available G Δ) (available G Γ) π := by
  intro f r
  exact .inl ((show Tower.Known Γ f from r).comp m)

theorem unpack {f : X → Item G} (a : Obs G Γ f) : Known G Γ f := by
  have h : Tower.Known Γ (fun x => (f x).val) := by
    rcases a with h | ⟨z,q⟩
    · exact h
    rw [show (fun x => (f x).val)=(fun _ => z) from funext q]
    exact Tower.Known.const _ _
  rcases h with ⟨g,r,v⟩|⟨t,v⟩
  · have k : image G ∘ f = g := funext fun x =>
      Sum.inl.inj ((inl (f x)).symm.trans (congrFun v x))
    unfold Known
    rw [k]
    exact r
  have k : image G ∘ f = (fun _ => SetTree.omega G.ar) := by
    funext x
    cases (inl (f x)).symm.trans (congrFun v x)
  unfold Known
  rw [k]
  exact SetTree.Expr.const _ _

theorem quantTime {P : X → Time G → Prop} (d : ∀ {Y : Type} {Δ : Ctx B Y}
    (π : Y → X), Map Δ Γ π → ∀ i, Vis G Δ i → Simple Δ (fun y => P (π y) (i y))) :
    Simple Γ (fun x => ∃ i, P x i) := by
  have a : Simple Γ (fun x => ∃ n : Reduct.Num (V G), ∃ j : O (H G),
      ∃ r t, P x (time (B:=base G) (Windowed.Slot.grid (H G) n j) r t)) := by
    refine exNum ?_
    intro Y Δ π m n h
    refine exOrd ?_
    intro Z Θ ρ l j e
    refine exNum (G:=G) ?_
    intro U Λ σ u r v
    refine exNum (G:=G) ?_
    intro W Ψ τ q t w
    let s := m.trans (l.trans (u.trans q))
    exact d _ s _ ⟨known_term (carry h (l.trans (u.trans q))),fun _ =>
      known_term (carry e (u.trans q)),known_term (carry v q),known_term w⟩
  refine a.congr fun x => ⟨fun ⟨_,_,_,_,t⟩ => ⟨_,t⟩,?_⟩
  rintro ⟨i,l⟩
  have e : Windowed.Slot.grid (H G) (ofLex (ofLex i).1).1
      (last (H G) (ofLex i).1) = (ofLex i).1 := by
    apply ofLex.injective
    refine Prod.ext rfl (ofLex.injective ?_)
    funext k
    fin_cases k
    rfl
  refine ⟨(ofLex (ofLex i).1).1,last (H G) (ofLex i).1,(ofLex (ofLex i).2).1,(ofLex (ofLex i).2).2,?_⟩
  rw [e]
  exact l

theorem lt_time {p q : X → Time G} (a : Vis G Γ p) (b : Vis G Γ q) :
    letI := Canonical.numOrder (H G)
    Simple Γ (fun x => p x < q x) := by
  letI := Canonical.numOrder (H G)
  have u : Input (H G) (available G Γ) (fun x => (ofLex (p x)).1) := ⟨a.lead,a.ords⟩
  have v : Input (H G) (available G Γ) (fun x => (ofLex (q x)).1) := ⟨b.lead,b.ords⟩
  refine lower (G:=G) (((NameCode.lt_ambient u v).or ((index_eq u v).and
    ((BoundedDef.Def.mem a.depth b.depth).or (((BoundedDef.Def.eq a.depth b.depth).and
      (BoundedDef.Def.mem a.slot b.slot)))))).congr fun x => ?_)
  conv_rhs => rw [Prod.Lex.lt_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
  conv_rhs => rw [Prod.Lex.lt_iff]
  exact or_congr Iff.rfl (and_congr Subtype.val_inj Iff.rfl)

#print axioms quantTime
#print axioms lt_time
end
end GapStudy.GapNext.Rich

