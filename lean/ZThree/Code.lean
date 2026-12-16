import ZThree.Contexts

/-!
Coding of uniform predicates. The prefix is a list of polarities,
so merging and reordering can be checked independently of the
matrix's internal number and set quantifiers.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term interlace)
open Function
variable {M : Model} {X Y Z : Type}
    {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X} {P Q : X → Prop}
    {s t : List Bool} {b : Bool}

def Code (Γ : Ctx M X) (s : List Bool) (P : X → Prop) : Prop :=
  ∃ p : Front, p.signs = s ∧ ∃ v, Allowed Γ v ∧ ∀ x, p.eval (v x) ↔ P x

abbrev Simple (Γ : Ctx M X) := Code Γ []

theorem Code.comp (p : Code Γ s P) (k : Map Δ Γ π) : Code Δ s (P ∘ π) := by
  obtain ⟨a,e,v,h,r⟩ := p
  exact ⟨a,e,_,h.comp k,fun y => r _⟩

theorem Code.congr (p : Code Γ s P) (e : ∀ x, P x ↔ Q x) : Code Γ s Q :=
  (show P=Q from funext fun x => propext (e x)) ▸ p

theorem Code.flip (p : Code Γ s P) : Code Γ (s.map Bool.not) (fun x => ¬P x) := by
  obtain ⟨a,rfl,v,h,r⟩ := p
  exact ⟨a.negate,a.negate_signs,v,h,fun x => (a.negate_eval _).trans (not_congr (r x))⟩

theorem Code.bind {R : X → M.F → Prop}
    (q : Code Γ.upF s (fun w => R w.1 w.2)) (b : Bool) :
    Code Γ (b::s) (fun x => quantify b (R x)) := by
  obtain ⟨a,rfl,v,h,r⟩ := q
  obtain ⟨d,u,e,t⟩ := bindF h
  refine ⟨.bind b (a.rename d),by simp [Front.signs],u,e,fun x => qcongr b ?_⟩
  intro z
  exact (a.rename_eval _ _).trans (by rw [t];exact r (x,z))

theorem Code.openHead (p : Code Γ (b::s) P) :
    ∃ R : X → M.F → Prop, Code Γ.upF s (fun w => R w.1 w.2) ∧
      ∀ x, P x ↔ quantify b (R x) := by
  obtain ⟨a,e,v,h,r⟩ := p
  cases a with
  | leaf => contradiction
  | bind b' a =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨fun x y => a.eval ((v x).top y),⟨a,rfl,_,h.shift,fun _ => Iff.rfl⟩,fun x => (r x).symm⟩

theorem Code.low_iff : Simple Γ P ↔
    ∃ p : Low, ∃ v, Allowed Γ v ∧ ∀ x, p.eval (v x) ↔ P x := by
  constructor
  · rintro ⟨p,h,v,e,l⟩
    cases p with
    | leaf p => exact ⟨p,v,e,l⟩
    | bind => contradiction
  rintro ⟨p,v,e,l⟩
  exact ⟨.leaf p,rfl,v,e,l⟩

def join (v u : X → Env M) (x : X) : Env M :=
  ⟨interlace (v x).n (u x).n,interlace (v x).r (u x).r,interlace (v x).f (u x).f⟩

theorem Allowed.join {v u : X → Env M} (h : Allowed Γ v) (l : Allowed Γ u) :
    Allowed Γ (Local.join v u) := by
  constructor <;> intro i <;> unfold Local.join interlace <;> dsimp only <;> split
  · exact h.num _
  · exact l.num _
  · exact h.real _
  · exact l.real _
  · exact h.fam _
  · exact l.fam _

def reindex (p : Low) (d : ℕ → ℕ) := ((p.renameN d).renameR d).rename d

theorem reindex_eval (p : Low) (d : ℕ → ℕ) (v : Env M) :
    (reindex p d).eval v ↔ p.eval ⟨v.n ∘ d,v.r ∘ d,v.f ∘ d⟩ := by
  rw [reindex,Low.rename_eval,Low.renameR_eval,Low.renameN_eval]
  rfl

theorem Simple.and (p : Simple Γ P) (q : Simple Γ Q) : Simple Γ (fun x => P x ∧ Q x) := by
  obtain ⟨a,v,h,l⟩ := Code.low_iff.mp p
  obtain ⟨b,u,k,r⟩ := Code.low_iff.mp q
  let d := fun i : ℕ => 2*i
  let e := fun i : ℕ => 2*i+1
  refine Code.low_iff.mpr ⟨.and (reindex a d) (reindex b e),_,h.join k,?_⟩
  intro x
  rw [Low.eval,reindex_eval,reindex_eval]
  simpa only [join,d,e,Function.comp_def,OmegaY.PTO.Gap.SetTree.even,OmegaY.PTO.Gap.SetTree.odd] using
    and_congr (l x) (r x)

theorem Simple.neg (p : Simple Γ P) : Simple Γ (fun x => ¬ P x) := p.flip
theorem Simple.or (p : Simple Γ P) (q : Simple Γ Q) : Simple Γ (fun x => P x ∨ Q x) :=
  (p.neg.and q.neg).neg.congr fun _ => by tauto
theorem Simple.imp (p : Simple Γ P) (q : Simple Γ Q) : Simple Γ (fun x => P x → Q x) :=
  (p.and q.neg).neg.congr fun _ => by tauto
theorem Simple.iff (p : Simple Γ P) (q : Simple Γ Q) : Simple Γ (fun x => P x ↔ Q x) :=
  ((p.imp q).and (q.imp p)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Simple.allN {R : X → M.N → Prop}
    (p : Simple Γ.upN (fun w => R w.1 w.2)) : Simple Γ (fun x => ∀ y, R x y) := by
  obtain ⟨a,v,h,l⟩ := Code.low_iff.mp p
  obtain ⟨d,u,e,t⟩ := bindN h
  refine Code.low_iff.mpr ⟨.all .num (a.renameN d),u,e,?_⟩
  intro x
  refine forall_congr' fun y : M.N => (a.renameN_eval d _).trans ?_
  rw [t]
  exact l (x,y)

theorem Simple.allR {R : X → M.R → Prop}
    (p : Simple Γ.upR (fun w => R w.1 w.2)) : Simple Γ (fun x => ∀ y, R x y) := by
  obtain ⟨a,v,h,l⟩ := Code.low_iff.mp p
  obtain ⟨d,u,e,t⟩ := bindR h
  refine Code.low_iff.mpr ⟨.all .real (a.renameR d),u,e,?_⟩
  intro x
  refine forall_congr' fun y : M.R => (a.renameR_eval d _).trans ?_
  rw [t]
  exact l (x,y)

theorem allN {R : X → M.N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.num f → Simple Δ (fun y => R (π y) (f y))) : Simple Γ (fun x => ∀ y, R x y) :=
  Simple.allN (p _ (Map.upN Γ) Prod.snd (.inl (.inl rfl)))

theorem allR {R : X → M.R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.real f → Simple Δ (fun y => R (π y) (f y))) : Simple Γ (fun x => ∀ y, R x y) :=
  Simple.allR (p _ (Map.upR Γ) Prod.snd (.inl (.inl rfl)))

theorem exN {R : X → M.N → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.num f → Simple Δ (fun y => R (π y) (f y))) : Simple Γ (fun x => ∃ y, R x y) :=
  (allN (R:=fun x y => ¬R x y) (fun π m f h => (p π m f h).neg)).neg.congr fun _ => by simp

theorem exR {R : X → M.R → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.real f → Simple Δ (fun y => R (π y) (f y))) : Simple Γ (fun x => ∃ y, R x y) :=
  (allR (R:=fun x y => ¬R x y) (fun π m f h => (p π m f h).neg)).neg.congr fun _ => by simp

#print axioms Code.bind
#print axioms Code.openHead
#print axioms Simple.and
#print axioms exR
end GapStudy.ThreeSort.Local
