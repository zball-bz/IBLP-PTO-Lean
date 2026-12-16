import ZThree.HighDef

/-!
One step of a growing chain. Every previous ordinal is below the
new one, with a partial enumeration of its stage already present
below the new ordinal. A single large enough enumeration suffices
to prove the simultaneous existence assertion.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D} {a b c g i u z : Obj D} {r : ℕ}
    {X : Type} {τ : Input D X} {f x y : X → Obj D}

def Raises (K : Space D) (u y : Obj D) := mem u y ∧ Finds (level K) y u

def Above (K : Space D) (b g i y : Obj D) :=
  Ordinal y ∧ Raises K b y ∧
    ∀ j, mem j i → ∀ u, before u g → At g j u → Raises K u y

def Leap (K : Space D) (b g i y : Obj D) := First (Above K b g i) y

theorem raises_plain (k : W.has (level K)) (p : Mark W τ x) (q : Mark W τ y) :
    Plain W τ (fun w => Raises K (x w) (y w)) := by
  refine (Plain.mem p q).and ?_
  intro V e Y υ π m
  exact (Mark.const (e k)).finds (m.pull (q.widen e)) (m.pull (p.widen e))

theorem above_plain (k : W.has (level K)) (l : W.has b)
    (d : Mark W τ f) (p : Mark W τ x) (q : Mark W τ y) :
    Plain W τ (fun w => Above K b (f w) (x w) (y w)) := by
  refine (Plain.ordinal q).and
    ((raises_plain k (Mark.const l) q).and (Plain.forallPart false p ?_))
  intro Y υ π m j t
  refine Plain.forallPart true (m.pull d) ?_
  intro Z κ ρ n u a
  let e := m.trans n
  exact (Plain.entry (e.pull d) (n.pull t) a).imp (raises_plain k a (e.pull q))

theorem leap_plain (k : W.has (level K)) (l : W.has b)
    (d : Mark W τ f) (p : Mark W τ x) (q : Mark W τ y) :
    Plain W τ (fun w => Leap K b (f w) (x w) (y w)) := by
  refine (above_plain k l d p q).and (Plain.forallPart true q ?_)
  intro Y υ π m j t
  exact (above_plain k l (m.pull d) (m.pull p) t).neg

theorem earlier_upper {x' : Obj D} (p : Inside S x') (o : Ordinal x')
    (v : Inside S g) (h : Sweep (level K) x' g) :
    Raises K x' (ordinal S) :=
  ⟨(mem_ordinal _ _).mpr ⟨p,o⟩,g,(before_ordinal _ _).mpr v,h⟩

theorem exists_above (p : Prepared W (r+1) K)
    (l : W.has b) (o : Ordinal b) (d : W.has g)
    (h : ∀ j u, At g j u → Ordinal u) (i : Obj D) :
    ∃ y, W.has y ∧ Above K b g i y := by
  obtain ⟨A,v,_,t⟩ := large_stage p.schemas p.numbers (Scope.dbl l d)
  obtain ⟨m,n⟩ := t.double ((dbl_eq _ _ _).mpr rfl)
  obtain ⟨f,u,w⟩ := p.cover _ v
  obtain ⟨B,e,_,z⟩ := large_stage p.schemas p.numbers (Scope.dbl v u)
  obtain ⟨s,a⟩ := z.double ((dbl_eq _ _ _).mpr rfl)
  have j : A ≤ B := Space.le_iff.mpr fun r => level_out _ (s.up r.1)
  refine ⟨_,Scope.ordinal_of_level e,ordinal_ord B,
    earlier_upper (m.up j) o a (Sweep.level w m),?_⟩
  intro x _ y _ q
  have b' := n.before q.bounds.2
  exact earlier_upper (b'.up j) (h _ _ q) a (Sweep.level w b')

theorem first_in {P : Obj D → Prop} (d : Predicate W P)
    (p : ∃ y, W.has y ∧ P y) : ∃ y, W.has y ∧ First P y := by
  obtain ⟨y,m,t⟩ := p
  obtain ⟨T,h,q⟩ := Scope.lower_stage m
  obtain ⟨u,v,w⟩ := d.sep h
  obtain ⟨z,k,l⟩ := least u ⟨y,(w _).mpr ⟨(mem_level _ _).mpr q,t⟩⟩
  obtain ⟨c,d⟩ := (w _).mp k
  exact ⟨_,Scope.down v k,d,fun x a b => l _ a ((w _).mpr
    ⟨(mem_level _ _).mpr (((mem_level _ _).mp c).before a),b⟩)⟩

#print axioms exists_above
end GapStudy.ThreeSort.Local.Obj
