import ZThree.HighSteps

/-! The clock for the uniform endpoint bound has a row for every
internal natural number. Each row has a complete kappa-sequence
and a final upper point. The least high ordinal over the entire
clock is a Delta-one function of the initial data.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {I g h d i k y : Obj D} {r : ℕ}
    {X : Type} {τ : Input D X} {a f l v : X → Obj D}

namespace HighStep

noncomputable def grid (K : Space D) :=
  product (omegaObj D) (adj (ordinal K) (ordinal K))

def Ladder (W : Scope D) (K : Space D) (d g : Obj D) :=
  Complete (grid K) Earlier (Step W K (grid K) false d) g

def Ceiling (W : Scope D) (K : Space D) (d y : Obj D) :=
  ∃ g, W.has g ∧ Ladder W K d g ∧ Step W K (grid K) true d g d y

theorem has (p : Prepared W (r+1) K) : W.has (grid K) :=
  Scope.product p.numbers.omega (Scope.adj p.first.1 p.first.1)
theorem well (p : Prepared W (r+1) K) : Well W (grid K) Earlier :=
  (well_mem p.numbers.omega).lex (well_mem (Scope.adj p.first.1 p.first.1))
    p.numbers.omega (Scope.adj p.first.1 p.first.1)

theorem ladder (p : Prepared W (r+1) K) (u : W.has d) : ∃ g, W.has g ∧ Ladder W K d g :=
  (equations p (has p) (well p) u).solve p.schemas

theorem ladder_delta (p : Prepared W (r+1) K) (d : Mark W τ a) (u : Mark W τ f) :
    Delta W 1 τ (fun z => Ladder W K (a z) (f z)) := by
  have m := has p
  let s := p.schemas.rules 1 (by omega)
  have t : Plain W τ (fun z => ∀ x, mem x (grid K) → HasRow (f z) x) := by
    refine Plain.forallPart false (Mark.const m) ?_
    intro Y υ π n x k
    exact row_plain (n.pull u) k
  refine Delta.and ?_ s (t.delta _)
  refine Delta.allPart s true u ?_
  intro Y υ π n x k
  refine Delta.allPart s true (n.pull u) ?_
  intro Z ξ ρ b y h
  let e := n.trans b
  have g := e.pull u
  have x' := b.pull k
  have q : Plain W ξ (fun z => Sufficient (grid K) Earlier (f (π (ρ z))) (x (ρ z))) := by
    refine Plain.forallPart false (Mark.const m) ?_
    intro I α σ j v l
    exact (Obj.earlier_test W l (j.pull x')).imp (row_plain (j.pull g) l)
  have z := ((Plain.mem x' (Mark.const m)).delta _).and s
    ((q.delta _).and s (delta p m false (e.pull d) g x' h))
  exact ((Plain.entry g x' h).delta _).imp s z

theorem ladder_compare (p : Prepared W (r+1) K) (u : W.has d)
    (c : W.has g) (w : W.has h) (a : Ladder W K d g) (b : Ladder W K d h) :
    Step W K (grid K) true d g d y ↔ Step W K (grid K) true d h d y :=
  congr (fun _ _ _ => Complete.agree (equations p (has p) (well p) u) c w a b _)

theorem ceiling_iff (p : Prepared W (r+1) K) (u : W.has d)
    (c : W.has g) (a : Ladder W K d g) :
    Ceiling W K d y ↔ Step W K (grid K) true d g d y := by
  exact ⟨fun ⟨h,w,b,t⟩ => (ladder_compare p u w c b a).mp t,
    fun t => ⟨_,c,a,t⟩⟩

theorem ceiling_delta (p : Prepared W (r+1) K) (d : Mark W τ a) (u : Mark W τ f) :
    Delta W 1 τ (fun z => Ceiling W K (a z) (f z)) := by
  have t := p.schemas.rules 1 (by omega)
  rintro (_|_)
  · refine oneEx ?_
    intro Y υ π m g h
    exact t.both (ladder_delta p (m.pull d) h false)
      (delta p (has p) true (m.pull d) h (m.pull d) (m.pull u) false)
  have h : Grade W true 1 τ (fun z => ∀ g, W.has g → Ladder W K (a z) g →
      Step W K (grid K) true (a z) g (a z) (f z)) := by
    refine oneAll ?_
    intro Y υ π m g h
    exact ((ladder_delta p (m.pull d) h).imp t
      (delta p (has p) true (m.pull d) h (m.pull d) (m.pull u))) true
  refine h.congr fun x b => ?_
  have v := d.active b
  exact ⟨fun f => by obtain ⟨g,l,k⟩ := ladder p v;exact ⟨_,l,k,f _ l k⟩,
    fun d _ l k => (ceiling_iff p v l k).mp d⟩

theorem ceiling (p : Prepared W (r+1) K) (u : W.has d) :
    ∃! y, W.has y ∧ Ceiling W K d y := by
  obtain ⟨g,h,t⟩ := ladder p u
  obtain ⟨y,k,l⟩ := exists_step p (has p) true u h u
  exact ⟨y,⟨k,_,h,t,l⟩,fun _ v => First.unique ((ceiling_iff p u h t).mp v.2) l⟩

end HighStep
#print axioms HighStep.ceiling_delta
#print axioms HighStep.ceiling
end GapStudy.ThreeSort.Local.Obj
