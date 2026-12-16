import ZThree.TupleBlocks

/-! The collection step closes the next level under both forms
of bounded quantification. Restricting witnesses on a given set
also gives separation at that level. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {f : X → Obj D} {R : X → Obj D → Prop}
    {P : (X × Obj D) × Obj D → Prop} {j : ℕ} {b c : Bool}

def Box (c : Bool) (f : X → Obj D) (P : (X × Obj D) × Obj D → Prop) (x : X) (a : Obj D) :=
  ∀ y, Part c y (f x) → ∃ z, mem z a ∧ P ((x,y),z)

theorem Rules.box (s : Rules W j) (c : Bool) (a : Mark W τ f)
    (p : Grade W b j (extra (extra τ)) P) :
    Grade W b j (extra τ) (fun w => Box c f P w.1 w.2) := by
  refine s.forallPart c a.fst ?_
  intro Y υ π m y h
  refine s.existsPart false (m.pull (Mark.snd W τ)) ?_
  intro Z κ ρ n z k
  exact p.comp ((((Subst.fst W τ).trans (m.trans n)).bind (n.pull h)).bind k)

theorem Rules.all_sig (s : Rules W j) (k : Collection W j)
    (c : Bool) (a : Mark W τ f)
    (p : Grade W false (j+1) (extra τ) (fun w => R w.1 w.2)) :
    Grade W false (j+1) τ (fun x => ∀ y, Part c y (f x) → R x y) := by
  obtain ⟨P,u,e⟩ := Grade.sig.mp p
  refine Grade.sig.mpr ⟨_,s.box c a u,?_⟩
  intro x d
  have w := a.active d
  obtain ⟨v,h,t⟩ := Scope.part_set (c:=c) w
  have q : Collects W v (fun y z => P ((x,y),z)) :=
    k (u.comp (((Subst.constant d (TwoArgs D)).bind (Mark.left _)).bind (Mark.right _))) h
  obtain ⟨g,l,r⟩ := q
  have m (y) (i : Part c y (f x)) : R x y ↔ ∃ z, W.has z ∧ P ((x,y),z) :=
    e _ (d.extra (Scope.lower w (part_prior i)))
  constructor
  · intro p
    exact ⟨g,l,fun y i => r _ ((t _).mpr i) ((m _ i).mp (p y i))⟩
  rintro ⟨g,l,r⟩ y i
  obtain ⟨z,v,q⟩ := r y i
  exact (m _ i).mpr ⟨_,Scope.down l v,q⟩

theorem Rules.some_sig (s : Rules W j) (c : Bool) (a : Mark W τ f)
    (p : Grade W false (j+1) (extra τ) (fun w => R w.1 w.2)) :
    Grade W false (j+1) τ (fun x => ∃ y, Part c y (f x) ∧ R x y) := by
  let Q := fun x y => Part c y (f x) ∧ R x y
  have k := s.meet ((Plain.part c (Mark.snd _ _) a.fst).grade false (j+1)) p
  exact (s.unbound (R:=Q) k).congr fun _ d => exists_congr fun _ =>
    and_iff_right_of_imp fun h => Scope.lower (a.active d) (part_prior h.1)

theorem Rules.step_some (s : Rules W j) (k : Collection W j)
    (c : Bool) (a : Mark W τ f) (p : Grade W b (j+1) (extra τ) (fun w => R w.1 w.2)) :
    Grade W b (j+1) τ (fun x => ∃ y, Part c y (f x) ∧ R x y) := by
  cases b with
  | false => exact s.some_sig c a p
  | true =>
    exact Grade.flip ((s.all_sig (R:=fun x y => ¬R x y) k c a p.neg).congr fun _ _ => by simp)

theorem Rules.sep_sig {A : Obj D → Prop} {a : Obj D} (s : Rules W j) (k : Collection W j)
    (p : Grade W false (j+1) (OneArg D) A) (h : W.has a) : Slice W a A := by
  obtain ⟨Q,u,e⟩ := Grade.sig.mp p
  have t : Grade W true j (TwoArgs D) (fun w => Q (w.1,w.2)) :=
    u.comp ((Subst.one (Mark.left _)).bind (Mark.right _))
  obtain ⟨v,l,m⟩ := k (R:=fun x y => Q (x,y)) t h
  have w := s.some (R:=fun x y => Q (x,y)) false (Mark.const l) u
  refine (s.sep w h).congr ?_
  intro x b
  have d := e _ (.one (Scope.down h b))
  exact ⟨fun ⟨z,g,t⟩ => d.mpr ⟨_,Scope.down l g,t⟩,fun p => m _ b (d.mp p)⟩

theorem Rules.step (s : Rules W j) (k : Collection W j) : Rules W (j+1) := by
  refine ⟨fun p q => s.step_both p q,fun c _ a p => s.step_some k c a p,?_⟩
  intro P b a p h
  cases b with
  | false => exact s.sep_sig k p h
  | true => exact ((s.sep_sig k p.neg h).neg h).congr fun _ _ => not_not

#print axioms Rules.all_sig
#print axioms Rules.step
end GapStudy.ThreeSort.Local.Obj
