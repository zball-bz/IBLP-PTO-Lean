import ZThree.Guards

/-! Uniform verification of a complete stage history with a varying
height. Introducing an additional history uses an existential family
block together with low guards for the order and ledger. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function Ledger Production Program
variable {M : Model} {D : Basis M} {B : Alphabet M}
    {X Y : Type} {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X}
    {H : X → Height B} {S T : X → Space D} {f : X → M.F} {i : X → M.R} {r : ℕ}

theorem Height.existsDef {P : X → Height B → Prop}
    (a : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ L, Visible Δ L → Exist (r+1) Δ (fun y => P (π y) (L y))) :
    Exist (r+1) Γ (fun x => ∃ H, P x H) := by
  let V := fun x => ∃ d e, ∃ h : Eligible B d e, P x ⟨d,e,h⟩
  have p : Exist (r+1) Γ V := by
    refine exF ?_
    intro Y Δ π m d t
    refine exF ?_
    intro Z Θ ρ n e k
    refine dguard ((eligible_def B (n.fam t) k).toDef _ _) ?_
    intro W Λ σ s h
    exact a _ ((m.trans n).trans s) (fun w => ⟨_,_,h w⟩)
      ⟨(n.trans s).fam t,s.fam k⟩
  exact p.congr fun _ =>
    ⟨fun ⟨d,e,h,t⟩ => ⟨⟨d,e,h⟩,t⟩,fun ⟨⟨d,e,h⟩,t⟩ => ⟨d,e,h,t⟩⟩

theorem Height.Visible.prior (h : Visible Γ H) (t : Term Γ.fam f) (p : Term Γ.real i) :
    View.Visible Γ (fun x => Ledger.prior (H x) (f x) (i x)) := by
  refine aggregate_def (V:=fun w => row B (f w)) (S:=fun w => below (H w) (i w)) ?_ ?_
  · exact ⟨fun m _ j => ((h.comp m).has j).and ((h.comp m).lt j (m.real p))⟩
  exact fun _ m _ u => row_def B (m.fam t) u

theorem Height.Visible.total (h : Visible Γ H) (t : Term Γ.fam f) :
    View.Visible Γ (fun x => Ledger.total (H x) (f x)) :=
  aggregate_def (V:=fun w => row B (f w)) (One.param h.carrier)
    (fun _ m _ u => row_def B (m.fam t) u)

theorem Height.Visible.runs (h : Visible Γ H) (t : Term Γ.fam f) (o : Instruction B) :
    Simple Γ (fun x => Runs o (H x) (f x)) := by
  refine allR ?_
  intro Y Δ π m i k
  refine ((h.comp m).has k).imp (allR ?_)
  intro Z Θ ρ n y u
  have p := (m.trans n).fam t
  have v := (h.comp (m.trans n)).prior p (n.real k)
  exact (B.edge_def p (n.real k) u).iff (write_def B (added_def B v (o.low v) (n.real k)) u)

namespace Space

structure Visible (Γ : Ctx M X) (S : X → Space D) : Prop where
  height : Height.Visible Γ (fun x => (S x).h)
  graph : Term Γ.fam (fun x => (S x).g)

theorem Visible.comp (h : Visible Γ S) (m : Map Δ Γ π) : Visible Δ (S ∘ π) :=
  ⟨h.height.comp m,m.fam h.graph⟩

theorem Visible.const (A : Space D) : Visible Γ (fun _ => A) :=
  ⟨.const _,Term.const _⟩

theorem Visible.model (h : Visible Γ S) : View.Visible Γ (fun x => (S x).model) :=
  h.height.total h.graph

theorem Visible.birth (h : Visible Γ S) {a : ∀ x, (S x).Label}
    (p : Term Γ.real (fun x => (a x).val)) (q : Term Γ.real i) :
    Simple Γ (fun x => (S x).Born (a x) (i x)) :=
  (h.height.has q).and ((row_def D.B h.graph q).has.eval p)

theorem existsDef {P : X → Space D → Prop}
    (a : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ L, Visible Δ L → Exist (r+1) Δ (fun y => P (π y) (L y))) :
    Exist (r+1) Γ (fun x => ∃ S, P x S) := by
  let o := instruction D.B D.ops
  let V := fun x => ∃ A g, ∃ h : Runs o A g, P x ⟨A,g,h⟩
  have p : Exist (r+1) Γ V := by
    refine Height.existsDef ?_
    intro Y Δ π m A h
    refine exF ?_
    intro Z Θ ρ n g k
    refine dguard (((h.comp n).runs k o).toDef _ _) ?_
    intro W Λ σ s l
    exact a _ ((m.trans n).trans s) (fun w => ⟨_,_,l w⟩)
      ⟨h.comp (n.trans s),s.fam k⟩
  exact p.congr fun _ =>
    ⟨fun ⟨d,e,h,t⟩ => ⟨⟨d,e,h⟩,t⟩,fun ⟨⟨d,e,h⟩,t⟩ => ⟨d,e,h,t⟩⟩

end Space
#print axioms Height.Visible.runs
#print axioms Space.existsDef
end GapStudy.ThreeSort.Local
