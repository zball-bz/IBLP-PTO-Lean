import GapNext.RichStep

/-! A low relation on phases and old payloads is readable by one bounded
formula in the common ambient structure. Pairing and the decoding test run in the old head. -/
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

open HeadClock.NameCode (pack pair pair_inj pair_graph)
open OldInduction (old)

def stamp (G : Local.Ground B) (p : Time G) (z : Item G) :=
  pack (H G) ((ofLex p).1,pair (H G) (old (H G) (ofLex (ofLex p).2).1)
    (pair (H G) (old (H G) (ofLex (ofLex p).2).2) z))

theorem stamp_inj {i j : Time G} {u v : Item G} (e : stamp G i u = stamp G j v) :
    i=j ∧ u=v := by
  obtain ⟨r,k⟩ := Prod.mk.inj (NameCode.pack_inj (H G) 0 e)
  obtain ⟨m,q⟩ := pair_inj k
  obtain ⟨n,t⟩ := pair_inj q
  exact ⟨ofLex.injective (Prod.ext r (ofLex.injective (Prod.ext
    (OldInduction.old_inj _ m) (OldInduction.old_inj _ n)))),t⟩

theorem stamp_def {Ω : Set (X → Tower.U B G.ar)} {i : X → Time G} {z y : X → Item G}
    (a : TermPhase (H G) Ω i) (l : BoundedDef.Term Ω (fun x => (z x).val))
    (w : BoundedDef.Term Ω (fun x => (y x).val)) :
    BoundedDef.Def (V G) Ω (fun x => stamp G (i x) (z x) = y x) := by
  let Y := fun C => OldDef.At 0 C × OldDef.Obj C × OldDef.Obj C
  let Δ := NameCode.scope (X:=Y) (base G) Ω (fun x => (i x,z x,y x))
  have m : OldDef.Moment Δ (fun _ x => x.1) := ⟨⟨a.lead,a.ords⟩,a.depth,a.slot⟩
  have u : OldDef.Term Δ (fun _ x => x.2.1) := l
  have v : OldDef.Term Δ (fun _ x => x.2.2) := w
  have r := pair_graph m.left.graph (pair_graph m.right.graph u.graph)
  have f := NameCode.nest_graph (t:=fun _ x => ofLex (ofLex (ofLex x.1).1).2) m.stage.rest r
  exact NameCode.applyAt ((pair_graph m.stage.first.graph f).eq v.graph)

def Uniform (G : Local.Ground B) (R : Rel G) :=
  ∀ {Y : Type} {Δ : Ctx B Y} {i : Y → Time G} {z : Y → Item G},
    Vis G Δ i → Obs G Δ z → Simple Δ (fun y => R (i y) (z y))

theorem collect {R : Rel G} (r : Uniform G R) : ReadsPhase (H G) (X:=Unit) ∅ (fun _ => R) := by
  let P := fun y => ∃ i z, stamp G i z = y ∧ R i z
  have d : ∀ {X : Type} {Γ : Ctx B X} (f : X → Item G), Known G Γ f → Simple Γ (P ∘ f) := by
    intro X Γ f l
    refine quantTime ?_
    intro Y Δ π m i t
    refine exOld ?_
    intro Z Θ ρ b z s
    have v := t.comp ρ (visible_map G b)
    have u := known_term s
    exact (lower (G:=G) (stamp_def (i:=i ∘ ρ) (z:=z) (y:=f ∘ π ∘ ρ) v u
      (known_term (carry l (m.trans b))))).and (r (i:=i ∘ ρ) (z:=z) v u)
  obtain ⟨u,j⟩ := to_bound d
  intro X Ω π _ i z a t
  have k : BoundedDef.Def (V G) Ω (fun x => ∃ y : Item G,
      stamp G (i x) (z x)=y ∧ Mem (V G) y.val u) := by
    refine HullTriangle.exOld (H G) ?_
    intro Y Δ ρ m y l
    exact (stamp_def (i:=i ∘ ρ) (z:=z ∘ ρ) (y:=y) (a.comp _ m) (m.term t) l).and
      (BoundedDef.Def.mem l (.const u))
  refine k.congr fun x => ?_
  constructor
  · rintro ⟨_,rfl,h⟩
    obtain ⟨i',z',e,v⟩ := (j _).mp h
    obtain ⟨rfl,rfl⟩ := stamp_inj e
    exact v
  intro h
  exact ⟨_,rfl,(j _).mpr ⟨_,_,rfl,h⟩⟩

#print axioms stamp_inj
#print axioms stamp_def
#print axioms collect
end
end GapStudy.GapNext.Rich

