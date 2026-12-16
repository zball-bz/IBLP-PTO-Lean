import ZThree.Agreement

/-!
Recursion on a well-founded relation over an object in the
selected universe. Partial-solution certificates are existential
at level one. The proof never chooses a class-sized list of them.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b g h x y z : Obj D} {R : Obj D → Obj D → Prop}
    {Q : Obj D → Obj D → Obj D → Prop} {r : ℕ}

def Possible (W : Scope D) (a : Obj D) (R : Obj D → Obj D → Prop)
    (Q : Obj D → Obj D → Obj D → Prop) (x : Obj D) :=
  ∃ g, W.has g ∧ Solution a R Q g ∧ HasRow g x

def Complete (a : Obj D) (R : Obj D → Obj D → Prop) (Q : Obj D → Obj D → Obj D → Prop)
    (g : Obj D) := Solution a R Q g ∧ ∀ x, mem x a → HasRow g x

namespace Equations
variable (e : Equations W a R Q) (s : Schemas W (r+1))
include e s

theorem possible_test : Grade W false 1 (OneArg D) (Possible W a R Q) := by
  have l := s.rules 1 (by omega)
  have h := l.both (e.check l (Mark.snd W (OneArg D)))
    ((row_plain (Mark.snd W (OneArg D)) (Mark.id W).fst).grade false 1)
  exact (s.rules 0 (by omega)).unbound
    (R:=fun x g => Solution a R Q g ∧ HasRow g x) h

theorem collect_partial (h : W.has b)
    (p : ∀ x, mem x b → Possible W a R Q x) :
    ∃ g, W.has g ∧ Solution a R Q g ∧ ∀ x, mem x b → HasRow g x := by
  have l := s.rules 1 (by omega)
  have t := l.both (e.check l (Mark.right W)) ((row_plain (Mark.right W) (Mark.left W)).grade _ _)
  obtain ⟨v,m,k⟩ := s.sigma 0 (by omega)
    (R:=fun x g => Solution a R Q g ∧ HasRow g x) t h
  obtain ⟨u,c,f⟩ := l.sep (e.check l (Mark.id W)) m
  refine ⟨_,Scope.union c,e.merge c (fun _ q => ((f _).mp q).2),?_⟩
  intro x q
  obtain ⟨g,a,b,d⟩ := k _ q (p _ q)
  exact d.merge ((f _).mpr ⟨a,b⟩)

theorem all_possible : ∀ x, mem x a → Possible W a R Q x := by
  have p := (s.rules 1 (by omega)).sep (e.possible_test s) e.dom
  obtain ⟨b,m,t⟩ := p
  obtain ⟨g,u,h,l⟩ := e.collect_partial s m (fun _ k => ((t _).mp k).2)
  refine e.wf.induct e.dom ⟨_,m,t⟩ ?_
  intro x v ih
  by_cases k : HasRow g x
  · exact ⟨g,u,h,k⟩
  have a' : Sufficient a R g x := fun _ p q => l _ ((t _).mpr ⟨p,ih _ p q⟩)
  obtain ⟨y,w,r⟩ := e.extend u h v a'
  exact ⟨_,Scope.adj u (Scope.pair (Scope.down e.dom v) w),e.add u h v a' k w r,
    (entry_adj.mpr (.inr ⟨rfl,rfl⟩)).row⟩

theorem solve : ∃ g, W.has g ∧ Complete a R Q g :=
  e.collect_partial s e.dom (e.all_possible s)

theorem complete_test {X : Type} {τ : Input D X} {f : X → Obj D} (k : Mark W τ f) :
    Grade W false 1 τ (fun w => Complete a R Q (f w)) := by
  have t : Plain W τ (fun w => ∀ i, mem i a → HasRow (f w) i) := by
    refine Plain.forallPart false (Mark.const e.dom) ?_
    intro Y υ π m x v
    exact row_plain (m.pull k) v
  have l := s.rules 1 (by omega)
  exact l.both (e.check l k) (t.grade _ _)

end Equations

theorem Complete.agree (e : Equations W a R Q)
    (u : W.has g) (v : W.has h) (p : Complete a R Q g) (q : Complete a R Q h) :
    ∀ x y, At g x y ↔ At h x y := by
  intro x y
  constructor
  · intro m
    obtain ⟨z,_,d⟩ := q.2 _ (p.1.read m).1
    exact (e.agree u v p.1 q.1 m d).symm ▸ d
  intro m
  obtain ⟨z,_,d⟩ := p.2 _ (q.1.read m).1
  exact (e.agree u v p.1 q.1 d m) ▸ d

#print axioms Equations.all_possible
#print axioms Equations.solve
#print axioms Equations.complete_test
#print axioms Complete.agree
end GapStudy.ThreeSort.Local.Obj
