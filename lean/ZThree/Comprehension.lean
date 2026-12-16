import ZThree.Ranked

/-!
Closing a one-input compiled predicate with the two actual schemas.
The syntax of a lower guard does not change the polarity budget when
its quantifier agrees with the first block.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term along)
open OmegaY.PTO.Gap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Arithmetic
variable {M : Model} {X Y : Type}
    {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X} {P Q : X → Prop}
    {s : List Bool} {b : Bool} {i j : ℕ}

theorem level_instance (t : LevelCA M i) (k : Kind) (p : Front)
    (l : blocks b p.signs ≤ i) (ρ : Env M) :
    Realizes k ρ (fun w => p.eval w) := by
  have h : Comprehension M k p.full := by
    cases b
    · exact t.sigma k p l
    exact t k p l
  obtain ⟨y,u⟩ := h ρ
  exact ⟨y,fun x => (u x).trans (p.full_eval _)⟩

theorem Def.realizeN {P : M.N → Prop} (t : LevelCA M i) (p : Def b i (numCtx M) P) :
    ∃ X : M.R, ∀ x, M.lower x X ↔ P x := by
  let I := null M Unit
  have m : Map I.upN (numCtx M) Prod.snd := by
    constructor
    · rintro n (e|⟨a,h⟩)
      · obtain rfl := Set.mem_singleton_iff.mp e
        exact .inl (.inl rfl)
      exact .inr ⟨a,fun x => h _⟩
    · rintro _ (e|⟨z,h⟩)
      · exact (Set.notMem_empty _ e).elim
      exact .inr ⟨z,fun _ => h _⟩
    rintro _ (e|⟨z,h⟩)
    · exact (Set.notMem_empty _ e).elim
    exact .inr ⟨z,fun _ => h _⟩
  obtain ⟨_,l,a,rfl,v,h,e⟩ := p.comp m
  obtain ⟨d,u,_,f⟩ := bindN h
  obtain ⟨y,h⟩ := level_instance t .num (a.renameN d) (b:=b) (by simpa using l) (u ())
  refine ⟨y,fun x => (h x).trans ((a.renameN_eval d _).trans ?_)⟩
  rw [f]
  exact e ((),x)

theorem Def.realizeR {P : M.R → Prop} (t : LevelCA M i) (p : Def b i (realCtx M) P) :
    ∃ X : M.F, ∀ x, M.upper x X ↔ P x := by
  let I := null M Unit
  have m : Map I.upR (realCtx M) Prod.snd := by
    constructor
    · rintro _ (e|⟨z,h⟩)
      · exact (Set.notMem_empty _ e).elim
      exact .inr ⟨z,fun _ => h _⟩
    · rintro n (e|⟨a,h⟩)
      · obtain rfl := Set.mem_singleton_iff.mp e
        exact .inl (.inl rfl)
      exact .inr ⟨a,fun x => h _⟩
    rintro _ (e|⟨z,h⟩)
    · exact (Set.notMem_empty _ e).elim
    exact .inr ⟨z,fun _ => h _⟩
  obtain ⟨_,l,a,rfl,v,h,e⟩ := p.comp m
  obtain ⟨d,u,_,f⟩ := bindR h
  obtain ⟨y,h⟩ := level_instance t .real (a.renameR d) (b:=b) (by simpa using l) (u ())
  refine ⟨y,fun x => (h x).trans ((a.renameR_eval d _).trans ?_)⟩
  rw [f]
  exact e ((),x)

theorem Simple.realizeN {P : M.N → Prop} (t : LowCA M) (p : Simple (numCtx M) P) :
    ∃ X : M.R, ∀ x, M.lower x X ↔ P x :=
  (p.toDef true 0).realizeN (zero_iff.mpr t)

theorem Simple.realizeR {P : M.R → Prop} (t : LowCA M) (p : Simple (realCtx M) P) :
    ∃ X : M.F, ∀ x, M.upper x X ↔ P x :=
  (p.toDef true 0).realizeR (zero_iff.mpr t)

theorem Def.close {P : M.N → Prop} (t : LevelCA M i) (p : Def b i (numCtx M) P) :
    Reals M P := by
  obtain ⟨a,e⟩ := p.realizeN t
  exact ⟨a,funext fun x => propext (e x)⟩

theorem Def.strong {P : M.N → Prop} (m : Numeric M) (t : LevelCA M i)
    (p : Def b i (numCtx M) P)
    (step : ∀ x, (∀ y, M.pred lessIndex y x → P y) → P x) : ∀ x, P x := by
  letI := M.num
  exact m.ti P (p.close t) step

theorem Def.allN {R : X → M.N → Prop} (s : Singles M)
    (p : Univ (i+1) Γ.upN (fun w => R w.1 w.2)) : Univ (i+1) Γ (fun x => ∀ y, R x y) := by
  obtain ⟨_,l,a,rfl,v,h,e⟩ := p
  obtain ⟨d,u,r,f⟩ := bindN h
  refine ⟨_,?_,(a.renameN d).coded .num,rfl,u,r,fun x =>
    (Front.coded_eval s _ _ _).trans (forall_congr' fun y : M.N => (a.renameN_eval d _).trans ?_)⟩
  · rw [Front.coded_signs,Front.renameN_signs,first_cost,if_pos rfl];omega
  rw [f]
  exact e (x,y)

theorem Def.allR {R : X → M.R → Prop} (s : Singles M)
    (p : Univ (i+1) Γ.upR (fun w => R w.1 w.2)) : Univ (i+1) Γ (fun x => ∀ y, R x y) := by
  obtain ⟨_,l,a,rfl,v,h,e⟩ := p
  obtain ⟨d,u,r,f⟩ := bindR h
  refine ⟨_,?_,(a.renameR d).coded .real,rfl,u,r,fun x =>
    (Front.coded_eval s _ _ _).trans (forall_congr' fun y : M.R => (a.renameR_eval d _).trans ?_)⟩
  · rw [Front.coded_signs,Front.renameR_signs,first_cost,if_pos rfl];omega
  rw [f]
  exact e (x,y)

theorem piN {R : X → M.N → Prop} (s : Singles M)
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.num f → Univ (i+1) Δ (fun y => R (π y) (f y))) :
    Univ (i+1) Γ (fun x => ∀ y, R x y) :=
  Def.allN s (p _ (Map.upN Γ) Prod.snd (.inl (.inl rfl)))

theorem piR {R : X → M.R → Prop} (s : Singles M)
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.real f → Univ (i+1) Δ (fun y => R (π y) (f y))) :
    Univ (i+1) Γ (fun x => ∀ y, R x y) :=
  Def.allR s (p _ (Map.upR Γ) Prod.snd (.inl (.inl rfl)))

theorem sigN {R : X → M.N → Prop} (s : Singles M)
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.num f → Exist (i+1) Δ (fun y => R (π y) (f y))) :
    Exist (i+1) Γ (fun x => ∃ y, R x y) :=
  (piN (i:=i) (R:=fun x y => ¬R x y) s (fun π m f h => (p π m f h).neg)).neg.congr fun _ => by simp

theorem sigR {R : X → M.R → Prop} (s : Singles M)
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.real f → Exist (i+1) Δ (fun y => R (π y) (f y))) :
    Exist (i+1) Γ (fun x => ∃ y, R x y) :=
  (piR (i:=i) (R:=fun x y => ¬R x y) s (fun π m f h => (p π m f h).neg)).neg.congr fun _ => by simp

#print axioms Def.realizeN
#print axioms Def.realizeR
#print axioms Def.strong
#print axioms sigR
end GapStudy.ThreeSort.Local
