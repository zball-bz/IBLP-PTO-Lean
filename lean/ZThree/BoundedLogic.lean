import ZThree.LocalLogic

/-! Bounded quantification with respect to membership or the
canonical order. In particular the complete predecessor set of a
given object can serve as a search region. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
open OmegaY.PTO.Gap.Thin.BoundedDef (Term up)
variable {M : Model} {D : Basis M} {A B : Space D}
    {X Y Z : Type} {τ : Input D X} {υ : Input D Y} {κ : Input D Z}
    {Γ : Ctx M Y} {S : Y → Space D} {π : Y → X} {ρ : Z → Y}
    {f g : X → Obj D} {P : X → Obj D → Prop} {r : ℕ}

theorem Seen.bind {x : Y → Obj D} (h : Seen Γ S τ π) (a : Address Γ S x) :
    Seen Γ S (OmegaY.PTO.Gap.Thin.BoundedDef.up τ id) (fun w => (π w,x w)) := by
  rintro _ (rfl|⟨u,rfl⟩)
  · exact a
  exact h _ u.property

theorem Cost.existsDef (h : Cost false (r+1) (up τ id) (fun w => P w.1 w.2)) :
    Cost false (r+1) τ (fun x => ∃ y, P x y) := by
  obtain ⟨A,v⟩ := h
  refine ⟨A,?_⟩
  intro Y Γ S π s e a
  refine exClass s ?_
  intro Z Δ ρ m T l k y t
  exact v l ((e.comp m).trans k) (((a.comp m).up k).bind t)

theorem sigClass
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Term υ y → Cost false (r+1) υ (fun w => P (π w) (y w))) :
    Cost false (r+1) τ (fun x => ∃ y, P x y) :=
  Cost.existsDef (h _ (.fst τ) _ (Term.snd τ id))

variable [Adequate D]
theorem Column.range_before {f : Obj D → Obj D} {a : Obj D} (h : Column a f) :
    ∃ b, ∀ x, mem x a → ∀ y, before y (f x) → mem y b := by
  obtain ⟨g,e⟩ := h
  obtain ⟨S,i,rfl⟩ := rep g
  refine ⟨level S,?_⟩
  intro x m y n
  have p : Inside S (place S i) := ⟨i,rfl⟩
  have v := (p.down ((e _ _).mpr ⟨m,rfl⟩)).pair (pair_ok _ _)
  exact (mem_level _ _).mpr (v.2.before n)

theorem region (b : Term τ f) (cl : ∀ x y, P x y → before y (f x))
    (h : Small (up τ id) (fun w => P w.1 w.2)) :
    Small τ (fun x => ∃ y, P x y) := by
  constructor
  · obtain ⟨A,k⟩ := carry b
    obtain ⟨B,t⟩ := h.cost
    obtain ⟨C,u,v⟩ := Space.common A B
    refine ⟨C,?_⟩
    intro Y Γ S π s e q
    have a := k.weaken u e q
    refine zero.mpr ((exHere (P:=fun w y => P (π w) y) s ?_).congr ?_)
    · intro Z Δ ρ m y w
      exact zero.mp ((t.weaken v) (s.comp m) (e.comp m) ((q.comp m).bind w))
    intro i
    exact exists_congr fun y => and_iff_right_of_imp fun p =>
      (a.atStage i).before (cl _ _ p)
  intro a σ p
  obtain ⟨b,m⟩ := (column_term b p).range_before
  have j : Filtered (product a b) (fun w => P (σ (read true w)) (read false w)) := by
    refine h.filter (σ:=fun w => (σ (read true w),read false w)) ?_
    rintro _ (rfl|⟨u,rfl⟩)
    · exact Column.project false _ _
    exact (p _ u.property).up b
  refine (Filtered.project (S:=fun w v => P (σ w) v) j).congr ?_
  intro x l
  exact exists_congr fun y => and_iff_right_of_imp fun t => m _ l _ (cl _ _ t)

theorem someBefore (b : Term τ f)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Term υ y → Small υ (fun w => P (π w) (y w))) :
    Small τ (fun x => ∃ y, before y (f x) ∧ P x y) :=
  region b (fun _ _ e => e.1)
    ((Small.before (Term.snd τ id) (b.fst id)).and (h _ (.fst τ) _ (Term.snd τ id)))

theorem someMember (b : Term τ f)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Term υ y → Small υ (fun w => P (π w) (y w))) :
    Small τ (fun x => ∃ y, mem y (f x) ∧ P x y) :=
  region b (fun _ _ e => earlier e.1)
    ((Small.mem (Term.snd τ id) (b.fst id)).and (h _ (.fst τ) _ (Term.snd τ id)))

theorem everyBefore (b : Term τ f)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Term υ y → Small υ (fun w => P (π w) (y w))) :
    Small τ (fun x => ∀ y, before y (f x) → P x y) :=
  (someBefore (P:=fun x y => ¬P x y) b (fun _ m y t => (h _ m y t).neg)).neg.congr
    fun _ => by simp

theorem everyMember (b : Term τ f)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Term υ y → Small υ (fun w => P (π w) (y w))) :
    Small τ (fun x => ∀ y, mem y (f x) → P x y) :=
  (someMember (P:=fun x y => ¬P x y) b (fun _ m y t => (h _ m y t).neg)).neg.congr
    fun _ => by simp

#print axioms everyBefore
#print axioms sigClass
end GapStudy.ThreeSort.Local.Obj
