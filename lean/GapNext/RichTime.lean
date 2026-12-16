import GapNext.RichList

/-! An exact numbering of the relevant second-block phases. Every internal
phase occurs once, including all table slots and formula depths. -/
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
open Windowed NameEval NameEval.Schedule

variable {b : Limit (H G)}
namespace Listing
variable (L : Listing G b) {i j k : B.N} {p q : Time G}

def Active (b : Limit (H G)) (p : Time G) :=
  Clips.valid (B:=base G) b (ofLex p).1

def Numbered (n : B.N) (p : Time G) :=
  Active b p ∧ ∃ i r d : B.N, G.pack i (G.pack r d)=n ∧
    L.First i (last (H G) (ofLex p).1) ∧
    (copy G).e r=(ofLex (ofLex p).2).1 ∧ (copy G).e d=(ofLex (ofLex p).2).2

theorem active_low {p : X → Time G} (h : Vis G Γ p) :
    Simple Γ (fun x => Active b (p x)) := by
  apply lower (G:=G)
  have tag := BoundedDef.Def.eq (V:=V G) h.lead (BoundedDef.Term.const (Schedule.one (base G)).val)
  exact (tag.congr fun _ => ⟨fun l => Subtype.ext l,fun l => congrArg Subtype.val l⟩).and
    (BoundedDef.Def.mem (h.ords (Fin.last 0)) (.const (digit (H G) b.val)))

theorem numbered_low {n : X → B.N} {p : X → Time G} (t : Term Γ.num n) (h : Vis G Γ p) :
    Simple Γ (fun x => L.Numbered (n x) (p x)) := by
  refine Simple.and (active_low h) ?_
  refine Local.exN ?_
  intro Y Δ π m i l
  refine Local.exN ?_
  intro Z Θ ρ u r a
  refine Local.exN ?_
  intro W Λ σ v d e
  let k := m.trans (u.trans v)
  have w := h.comp _ (visible_map G k)
  have g := (Local.num ((u.trans v).num l)).pair G ((Local.num (v.num a)).pair G (Local.num e))
  exact (g.eq (Local.num (k.num t))).and
    ((L.first_low (x:=fun y => last (H G) (ofLex (p (π (ρ (σ y))))).1)
        ((u.trans v).num l) (w.ords (Fin.last 0))).and
      ((lower (G:=G) ((BoundedDef.Def.eq (known_term (visible_num G (v.num a))) w.depth).congr
          fun _ => ⟨fun l => Subtype.ext l,fun l => congrArg Subtype.val l⟩)).and
        (lower (G:=G) ((BoundedDef.Def.eq (known_term (visible_num G e)) w.slot).congr
          fun _ => ⟨fun l => Subtype.ext l,fun l => congrArg Subtype.val l⟩))))

theorem covers (h : Active b p) : ∃ n, L.Numbered n p := by
  obtain ⟨i,a⟩ := L.complete _ h.2
  obtain ⟨r,u⟩ := (copy G).e.surjective (ofLex (ofLex p).2).1
  obtain ⟨d,t⟩ := (copy G).e.surjective (ofLex (ofLex p).2).2
  exact ⟨_,h,i,r,d,rfl,a,u,t⟩

variable {L}
theorem Numbered.unique (a : L.Numbered i p) (s : L.Numbered j p) : i=j := by
  obtain ⟨_,i,r,d,rfl,h,u,v⟩ := a
  obtain ⟨_,j,t,w,rfl,k,e,f⟩ := s
  rw [h.unique k,(copy G).e.injective (u.trans e.symm),(copy G).e.injective (v.trans f.symm)]

theorem Numbered.single (a : L.Numbered i p) (s : L.Numbered i q) : p=q := by
  obtain ⟨b,i,r,d,rfl,h,u,v⟩ := a
  obtain ⟨c,j,t,w,l,k,e,f⟩ := s
  obtain ⟨rfl,l₂⟩ := SetTree.pair_inj G.ar l
  obtain ⟨rfl,rfl⟩ := SetTree.pair_inj G.ar l₂
  apply ofLex.injective
  refine Prod.ext (ofLex.injective (Prod.ext (b.1.trans c.1.symm) (ofLex.injective ?_)))
    (ofLex.injective (Prod.ext (u.symm.trans e) (v.symm.trans f)))
  funext i
  fin_cases i
  exact h.single k

#print axioms numbered_low
#print axioms Numbered.single
end Listing
end
end GapStudy.GapNext.Rich

