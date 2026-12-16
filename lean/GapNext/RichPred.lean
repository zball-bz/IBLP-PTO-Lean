import GapNext.SimpleStep
import ZThree.COrder

/-! Low formulas with all three sorts available as parameters. Guarded contexts
permit quantification over the internally well-founded part of the real diagrams. -/
namespace GapStudy.GapNext.Rich
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap Function OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open SetTree (Term)
variable {X Y Z : Type} {B : ThreeSort.Model}
    {Γ : Ctx B X} {Δ : Ctx B Y} {Θ : Ctx B Z} {π : Y → X} {ρ : Z → Y}
    {A : SetTree.Arithmetic B.pred (Arithmetic.Reals B)} {P Q : X → Prop}


def restrict (Γ : Ctx B X) (P : X → Prop) : Ctx B (Subtype P) :=
  ⟨SetTree.restrict Γ.num P,SetTree.restrict Γ.real P,SetTree.restrict Γ.fam P⟩

theorem sub (Γ : Ctx B X) (P : X → Prop) : Map (restrict Γ P) Γ Subtype.val :=
  ⟨fun h => h.sub P,fun h => h.sub P,fun h => h.sub P⟩

theorem guard {Q : Subtype P → Prop} (d : Simple Γ P) (h : Simple (restrict Γ P) Q) :
    Simple Γ (fun x => ∃ e : P x, Q ⟨x,e⟩) := by
  obtain ⟨p,v,l,r⟩ := Code.low_iff.mp h
  choose m a e using fun i => Term.unsub (s:=Γ.num) (P:=P) (l.num i)
  choose n b f using fun i => Term.unsub (s:=Γ.real) (P:=P) (l.real i)
  choose t c g using fun i => Term.unsub (s:=Γ.fam) (P:=P) (l.fam i)
  let σ : X → ThreeSort.Env B := fun x => ⟨fun i => m i x,fun i => n i x,fun i => t i x⟩
  have w : Simple Γ (fun x => p.eval (σ x)) :=
    Code.low_iff.mpr ⟨p,σ,⟨a,b,c⟩,fun _ => Iff.rfl⟩
  refine (d.and w).congr fun x => ?_
  have q (u : P x) : p.eval (σ x) ↔ Q ⟨x,u⟩ := by
    have eq : σ x = v ⟨x,u⟩ := by
      have j : (v ⟨x,u⟩).n = fun i => m i x := funext fun i => e i _
      have k : (v ⟨x,u⟩).r = fun i => n i x := funext fun i => f i _
      have l : (v ⟨x,u⟩).f = fun i => t i x := funext fun i => g i _
      simp only [σ,←j,←k,←l]
    rw [eq]
    exact r _
  exact ⟨fun ⟨u,m⟩ => ⟨u,(q _).mp m⟩,fun ⟨u,m⟩ => ⟨u,(q _).mpr m⟩⟩

theorem map_old (m : Map Δ Γ π) : SetTree.Map Δ.old Γ.old π := by
  refine ⟨fun h => m.num h,?_⟩
  intro r t
  have e : oldReal B ∘ (reals B).symm ∘ r = r := funext fun _ => (reals B).apply_symm_apply _
  rw [←e]
  exact old_of_term (m.real (old_term t))

theorem close (h : LowCA B) {P : B.N → Prop}
    (p : ∀ {X : Type} {Γ : Ctx B X} (u : X → B.N), Term Γ.num u → Simple Γ (P ∘ u)) :
    Arithmetic.Reals B P := by
  obtain ⟨r,t⟩ := (p _ (numId B)).realizeN h
  exact ⟨r,funext fun x => propext (t _)⟩

#print axioms guard
#print axioms map_old
#print axioms close
end GapStudy.GapNext.Rich

