import ZThree.ArithFunction

/-! Arithmetic formulas have bounded readings in the selected
universe. This provides the second half of transfer: the very
same formula that lifts standard geometry can be evaluated on
the internal set of natural numbers.
-/
namespace GapStudy.ThreeSort.Local.Arith
open Function
open Obj (Plain LocalRelation Here)
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Obj.Scope D}
    {X : Type} {Γ : Context}

structure Interprets (W : Obj.Scope D) (P : (X → M.N) → Prop)
    (Q : (X → Obj D) → Prop) : Prop where
  bounded : ∀ ⦃Y : Type⦄ ⦃τ : Obj.Input D Y⦄ ⦃σ : Y → X → Obj D⦄,
    (∀ i, Obj.Mark W τ (fun y => σ y i)) → Plain W τ (fun y => Q (σ y))
  eval : ∀ ρ, Q (Obj.natObj D ∘ ρ) ↔ P ρ

theorem Expr.interprets (n : Obj.Numerical W) (t : History.TrueArithmetic M) (p : Expr X) :
    ∃ Q, Interprets W (fun ρ => p.eval (model D.B.ar.raw t) ρ) Q := by
  induction p with
  | @eq X i j =>
    exact ⟨fun σ => σ i=σ j,fun _ _ _ h => Plain.eq (h i) (h j),
      fun _ => (Obj.nat_inj D).eq_iff⟩
  | @rel X k i j =>
    obtain ⟨R,p,q⟩ := Obj.program_index n k
    exact ⟨fun σ => R (σ i) (σ j),fun _ _ _ h => p (h i) (h j),fun _ => q _ _⟩
  | neg _ ih =>
    obtain ⟨Q,h⟩ := ih
    exact ⟨fun σ => ¬Q σ,fun _ _ _ k => (h.bounded k).neg,fun _ => not_congr (h.eval _)⟩
  | and _ _ ih jh =>
    obtain ⟨P,h⟩ := ih
    obtain ⟨Q,k⟩ := jh
    exact ⟨fun σ => P σ ∧ Q σ,fun _ _ _ m => (h.bounded m).and (k.bounded m),
      fun _ => and_congr (h.eval _) (k.eval _)⟩
  | @ex X p ih =>
    obtain ⟨Q,h⟩ := ih
    refine ⟨fun σ => ∃ z, Here z ∧ Q (adjoin σ z),?_,?_⟩
    · intro Y τ σ u
      refine Plain.existsPart false (Obj.Mark.const n.omega) ?_
      intro Z υ π m z a
      refine h.bounded (σ:=fun w => adjoin (σ (π w)) (z w)) ?_
      rintro (_|j)
      · exact a
      exact m.pull (u _)
    intro ρ
    have b (i) : Obj.natObj D ∘ adjoin ρ i =
        adjoin (Obj.natObj D ∘ ρ) (Obj.natObj D i) := by
      funext v
      cases v <;> rfl
    rw [Expr.eval]
    constructor
    · rintro ⟨z,m,q⟩
      obtain ⟨i,rfl⟩ := (Obj.numbers _).mp m
      exact ⟨i,(h.eval _).mp (by rw [b];exact q)⟩
    rintro ⟨i,v⟩
    exact ⟨_,Obj.nat_mem _ i,by rw [←b];exact (h.eval _).mpr v⟩

theorem Def.interpret {P : Pred Γ} (d : Def Γ P)
    (n : Obj.Numerical W) (t : History.TrueArithmetic M) :
    ∃ Q : (Γ.keys → Obj D) → Prop,
      (∀ ⦃Y : Type⦄ ⦃τ : Obj.Input D Y⦄ ⦃σ : Y → Γ.keys → Obj D⦄,
        (∀ i, Obj.Mark W τ (fun y => σ y i)) → Plain W τ (fun y => Q (σ y))) ∧
      ∀ u, Q (Obj.natObj D ∘ Γ.read (model D.B.ar.raw t) u) ↔ P (model D.B.ar.raw t) u := by
  obtain ⟨p,h⟩ := d
  obtain ⟨Q,q⟩ := p.interprets n t
  exact ⟨_,q.bounded,fun _ => (q.eval _).trans (h _ _)⟩

theorem DefRelation.set {F : Relation} (d : DefRelation F) (n : Obj.Numerical W)
    (t : History.TrueArithmetic M) :
    ∃ R : Obj D → Obj D → Prop, LocalRelation W R ∧
      ∀ i j, R (Obj.natObj D i) (Obj.natObj D j) ↔ F (model D.B.ar.raw t) i j := by
  have e := d ((Carries.fst _).mark (Mark.snd empty)).term (Mark.snd (up empty)).term
  obtain ⟨Q,b,h⟩ := e.interpret n t
  let ρ := fun x y => adjoin (adjoin (Empty.elim : Empty → Obj D) x) y
  refine ⟨fun x y => Q (ρ x y),?_,?_⟩
  · intro X τ f g i j
    refine b (σ:=fun x => ρ (f x) (g x)) ?_
    rintro (_|(_|k))
    · exact j
    · exact i
    exact nomatch k
  intro i j
  have eq : ρ (Obj.natObj D i) (Obj.natObj D j)=
      Obj.natObj D ∘ (up (up empty)).read (model D.B.ar.raw t) (((),i),j) := by
    funext k
    rcases k with _|(_|k)
    · rfl
    · rfl
    exact nomatch k
  change Q (ρ (Obj.natObj D i) (Obj.natObj D j)) ↔ _
  exact (Iff.of_eq (congrArg Q eq)).trans (h (((),i),j))

#print axioms DefRelation.set
end GapStudy.ThreeSort.Local.Arith
