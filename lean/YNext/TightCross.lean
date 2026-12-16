import YNext.TightReplace

/-! The internal pointwise image of two old sets. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}


def Relation3 (B : Case n) (P : B.O→B.O→B.O→Prop) :=
  ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x y z : Y→B.O),
    Object B Γ x → Object B Γ y → Object B Γ z → Def B.H Γ (fun t => P (x t) (y t) (z t))

theorem cross {P : B.O→B.O→B.O→Prop} (p : Relation3 B P)
    (w : ∀ x y, ∃ u, ∀ z, P x y z ↔ z=u) (s d : B.O) :
    ∃ f, ∀ z, Mem B.rel z f ↔ ∃ x, Mem B.rel x s ∧ ∃ y, Mem B.rel y d ∧ P x y z := by
  let F := fun (x u : B.O) => ∀ z, Mem B.rel z u ↔ ∃ y, Mem B.rel y d ∧ P x y z
  have t : Relation B F := by
    intro Y Γ x u h e
    refine allObj ?_
    intro Z Δ π v z a
    refine (member a (e.comp _ v)).iff (exObj ?_)
    intro J Θ ρ l y k
    exact (member k (object_const _)).and (p _ _ _ (h.comp _ (v.trans l)) k (a.comp _ l))
  have h (x : B.O) : ∃ u, F x u := by
    have d₀ : Relation B (P x) := fun _ _ _ _ a b => p _ _ _ (object_const _) a b
    exact d₀.replace d fun y _ => w x y
  obtain ⟨q,b⟩ := t.replace s (fun i _ => by
    obtain ⟨u,z⟩ := h i
    exact ⟨u,fun v => ⟨fun l => Image.ext B.H.model fun x => (l x).trans (z x).symm,
      fun l => l.symm ▸ z⟩⟩)
  obtain ⟨f,r⟩ := Parse.Descent.union_obj B.H.model.union q
  refine ⟨f,fun z => (r z).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,l,k⟩
    obtain ⟨x,e,m⟩ := (b u).mp l
    exact ⟨x,e,(m _).mp k⟩
  rintro ⟨x,e,m⟩
  obtain ⟨u,t⟩ := h x
  exact ⟨u,(b u).mpr ⟨x,e,t⟩,(t _).mpr m⟩

def Adds (s d f : B.O) := ∀ t, Mem B.rel t f ↔ Mem B.rel t s ∨ t=d

theorem view_Adds (p : Object B Γ u) (q : Object B Γ v) (t : Object B Γ w) :
    Def B.H Γ (fun y => Adds (u y) (v y) (w y)) := by unfold Adds;inside_form

def Widen (s d : B.O) :=
  ∀ z, Mem B.rel z d ↔ Mem B.rel z s ∨
    (∃ x, Mem B.rel x s ∧ ∃ y, Mem B.rel y s ∧ z=box x y) ∨
    (∃ x, Mem B.rel x s ∧ ∃ y, Mem B.rel y s ∧ Adds x y z)

theorem view_Widen (p : Object B Γ u) (q : Object B Γ v) :
    Def B.H Γ (fun y => Widen (u y) (v y)) := by unfold Widen;inside_form

theorem widen (s : B.O) : ∃ d, Widen s d := by
  have p : Relation3 B (fun x y z => z=box x y) := by
    intro Y Γ x y z a b c;inside_form
  have q : Relation3 B Adds := fun _ _ _ _ _ a b c => view_Adds a b c
  obtain ⟨f,h⟩ := cross p (fun x y => ⟨_,fun _ => Iff.rfl⟩) s s
  obtain ⟨g,k⟩ := cross q (fun x y => by
    obtain ⟨u,d⟩ := HeadClock.NameCode.adjoin B.H x y
    exact ⟨u,fun z => ⟨fun e => Image.ext B.H.model fun w => (e w).trans (d w).symm,
      fun e => e.symm ▸ d⟩⟩) s s
  obtain ⟨v,w⟩ := Parse.Descent.join_obj B.H.model.union B.H.model.pair f g
  obtain ⟨d,r⟩ := Parse.Descent.join_obj B.H.model.union B.H.model.pair s v
  exact ⟨d,fun z => (r z).trans (or_congr Iff.rfl ((w _).trans (or_congr (h z) (k z))))⟩

theorem Widen.unique (p : Widen s d) (q : Widen s h) : d=h :=
  Image.ext B.H.model fun z => (p z).trans (q z).symm

theorem Widen.includes (p : Widen s d) (q : Mem B.rel h s) : Mem B.rel h d :=
  (p _).mpr (.inl q)

#print axioms widen
end
end YNext.Inside.Language
