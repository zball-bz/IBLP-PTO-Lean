import Strong.Codes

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
variable {I E J L y : B.R} {i j k n : B.N} {p q u v : O (H G)} {f g : Item G}


theorem no_cut (w : Weak.Clock G I E) : ¬Strong.Cut G I E I E := by
  rintro ⟨c,mc,F,p,_,b⟩
  let R := fun i => ∃ y, Strong.Hits G I E F c i y ∧ Weak.Before G E y i
  have d : Simple (numCtx B) R := by
    refine exN ?_
    intro Y Δ π m y v
    have i := m.num (numId B)
    exact ((Simple.mem v (Term.const I)).and ((G.bits (Term.const E) v (Term.const c)).and
      (G.bits (Term.const F) i v))).and (G.bits (Term.const E) v i)
  obtain ⟨Z,t⟩ := d.realizeN G.low
  obtain ⟨u,e⟩ := p _ mc
  obtain ⟨i,h,a,l⟩ := w.2.2.2 Z ⟨c,mc,(t _).mpr ⟨u,e,e.2.1⟩⟩
  obtain ⟨y,r,z⟩ := (t _).mp a
  obtain ⟨v,s⟩ := p _ r.1
  exact l y r.1 z ((t _).mpr ⟨_,s,(b _ r.1 _ s _ h _ r).2.mp z⟩)

def JoinAt (G : Ground B) (p q : O (H G)) (f g : Item G) (i j : B.N) :=
  ∃ x, NamedIndex G p f i x ∧ NamedIndex G q g j x

theorem join_real (G : Ground B) (p q : O (H G)) (f g : Item G) :
    ∃ r, ∀ i j, Weak.Before G r i j ↔ JoinAt G p q f g i j := by
  have d : ∀ {Y} {Δ : Ctx B Y} {i j}, Term Δ.num i → Term Δ.num j →
      Simple Δ (fun y => JoinAt G p q f g (i y) (j y)) := by
    intro Y Δ i j m e
    refine exOrd (G:=G) ?_
    intro Z Θ π l x h
    exact (index_low (p:=fun _ => p) (literal _) (literal f) (l.num m) h).and
      (index_low (p:=fun _ => q) (literal _) (literal g) (l.num e) h)
  obtain ⟨r,h⟩ := G.of_bits (P:=JoinAt G p q f g) d
  exact ⟨r,fun i j => (G.col_mem r i j).symm.trans (h i j)⟩

theorem AtOrdinal.earlier (a : AtOrdinal G p I E) (b : AtOrdinal G q J L) (t : p<q) :
    Strong.Earlier G I E J L := by
  obtain ⟨f,x⟩ := a
  obtain ⟨g,y⟩ := b
  obtain ⟨c,h⟩ := y.covers t
  obtain ⟨r,e⟩ := join_real G p q f g
  refine ⟨x.valid,c,y.atIndex h,r,?_,?_,?_⟩
  · intro i l
    obtain ⟨u,v⟩ := (x.dom _).mp l
    obtain ⟨j,w⟩ := y.covers (v.1.trans t)
    exact ⟨_,y.atIndex w,(y.edge w h).mpr v.1,(e _ _).mpr ⟨_,v,w⟩⟩
  · intro j l k
    obtain ⟨u,v⟩ := (y.dom _).mp l
    obtain ⟨i,w⟩ := x.covers ((y.edge v h).mp k)
    exact ⟨_,x.atIndex w,(e _ _).mpr ⟨_,w,v⟩⟩
  intro i _ u a j _ v b
  obtain ⟨w,m,k⟩ := (e _ _).mp a.2.2
  obtain ⟨z,l,g⟩ := (e _ _).mp b.2.2
  refine ⟨⟨?_,?_⟩,(x.edge m l).trans (y.edge k g).symm⟩
  · rintro rfl;exact k.2.unique ((l.2.single m.2) ▸ g.2)
  rintro rfl;exact m.2.unique ((g.2.single k.2) ▸ l.2)

theorem AtOrdinal.single (a : AtOrdinal G p I E) (b : AtOrdinal G q I E) : p=q := by
  rcases lt_trichotomy p q with l|l|l
  · exact (no_cut a.valid (a.earlier b l).2).elim
  · exact l
  exact (no_cut a.valid (b.earlier a l).2).elim

#print axioms AtOrdinal.earlier
#print axioms AtOrdinal.single

end
end GapStudy.GapNext.Rich
