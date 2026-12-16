import ZThree.OmegaRec

/-! Pulling a supported object predicate back along a realized
function. The computation has an explicit bound supplied by its
graph, so this substitution preserves the level of the predicate. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b μ x y : Obj D} {f : Obj D → Obj D} {r j : ℕ}
    {P : Obj D → Prop} {c : Bool}

theorem SetMap.pull (d : SetMap W a f) (s : Rules W j)
    (t : W.has a) (p : Grade W c j (OneArg D) P) : Slice W a (P ∘ f) := by
  obtain ⟨g,u,k⟩ := d
  let Q := fun x => ∃ y, before y g ∧ At g x y ∧ P y
  have v : Grade W c j (OneArg D) Q := by
    refine s.existsPart true (Mark.const u) ?_
    intro X τ π m y h
    exact s.both ((Plain.entry (Mark.const u) (m.pull (Mark.id W)) h).grade _ _)
      (p.comp (.one h))
  refine (s.sep v t).congr ?_
  intro z m
  constructor
  · rintro ⟨_,_,e,l⟩
    obtain rfl := ((k _ _).mp e).2
    exact l
  intro l
  have h := (k _ _).mpr ⟨m,rfl⟩
  exact ⟨_,h.bounds.2,h,l⟩

theorem SetMap.induct (h : SetMap W (omegaObj D) f) (n : Numerical W) (s : Rules W j)
    (d : Grade W c j (OneArg D) P) (base : P (f (natObj D D.B.zero)))
    (step : ∀ i, P (f (natObj D i)) → P (f (natObj D (D.B.succ i)))) :
    ∀ i, P (f (natObj D i)) :=
  prev_induction n (h.pull s n.omega d) base step

theorem sub_fast {X : Type} {τ : Input D X} {i j : X → Obj D}
    (p : Mark W τ i) (q : Mark W τ j) : Fast W τ (fun x => Sub (i x) (j x)) := by
  refine allMember p ?_
  intro Y υ π m y t
  exact t.mem (m.mark q)

theorem sub_plain {X : Type} {τ : Input D X} {i j : X → Obj D}
    (p : Mark W τ i) (q : Mark W τ j) : Plain W τ (fun x => Sub (i x) (j x)) :=
  fun {_} e {_ _ _} k => sub_fast (k.pull (p.widen e)) (k.pull (q.widen e))

theorem SetMap.mono (h : SetMap W (omegaObj D) f) (n : Numerical W)
    (step : ∀ i, Sub (f (natObj D i)) (f (natObj D (D.B.succ i)))) :
    ∀ i, Here i → ∀ j, mem j i → Sub (f j) (f i) := by
  obtain ⟨g,u,k⟩ := h
  let P := fun i => ∀ j, mem j i → Sub (f j) (f i)
  let Q := fun i => ∀ j, mem j i → ∀ x, before x g → ∀ y, before y g →
    At g j x → At g i y → Sub x y
  have d : Predicate W Q := by
    intro X τ i p
    refine allMember p ?_
    intro Y υ π m j q
    refine allEarlier (Mark.const u) ?_
    intro Z κ ρ s x t
    refine allEarlier (Mark.const u) ?_
    intro L ξ σ l y a
    let e := s.trans l
    have x' := l.mark t
    exact ((Mark.const u).entry (e.mark q) x').imp
      (((Mark.const u).entry ((m.trans e).mark p) a).imp (sub_fast x' a))
  have v : Slice W (omegaObj D) P := by
    refine (d.sep n.omega).congr ?_
    intro i m
    constructor
    · intro q j a
      have x := (k _ _).mpr ⟨(ordinal_ord _).1 _ m _ a,rfl⟩
      have y := (k _ _).mpr ⟨m,rfl⟩
      exact q j a _ x.bounds.2 _ y.bounds.2 x y
    intro p j a x _ y _ b c
    obtain rfl := ((k _ _).mp b).2
    obtain rfl := ((k _ _).mp c).2
    exact p j a
  have q : ∀ i, P (natObj D i) := by
    refine prev_induction n v (fun _ m => (nat_zero _ m).elim) ?_
    intro i p j a
    rcases (nat_succ _ _).mp a with m|rfl
    · exact (p _ m).trans (step _)
    exact step _
  intro i m
  obtain ⟨j,rfl⟩ := (numbers _).mp m
  exact q j

theorem SetMap.directed (h : SetMap W (omegaObj D) f) (n : Numerical W)
    (step : ∀ i, Sub (f (natObj D i)) (f (natObj D (D.B.succ i))))
    {i j : Obj D} (u : Here i) (v : Here j) :
    ∃ k, Here k ∧ Sub (f i) (f k) ∧ Sub (f j) (f k) := by
  have l := h.mono n step
  rcases comparable (member_ord (ordinal_ord _) u) (member_ord (ordinal_ord _) v)
    with m|rfl|m
  · exact ⟨_,v,l _ v _ m,.refl _⟩
  · exact ⟨_,u,.refl _,.refl _⟩
  exact ⟨_,u,.refl _,l _ u _ m⟩

#print axioms SetMap.induct
#print axioms SetMap.directed
end GapStudy.ThreeSort.Local.Obj
