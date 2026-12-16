import GapNext.WeakTheory
import Joint.Low
import GapNext.Ranked

/-! A low formula may inspect an externally specified relation
in the family slot, as long as membership in that family is uniformly
boundedly definable. It need not be a directly supplied term. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.BoundedDef GapStudy.Joint
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {d f g a b x y : U}
    {i' j' : X → Num V} {x' y' : X → RealSort V} {g' : X → U}
    {I E : RealSort V} {r : ThreeSort.Env (view H)} {i j : Num V}

def Readable (Γ : Set (X → U)) (F : X → FamilySort V) :=
  ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
    ∀ x : Y → RealSort V, Term Δ (fun y => (x y).val) →
      Def V Δ (fun y => Mem V (x y).val (F (π y)).val)

structure Dynamic (Γ : Set (X → U)) (s : X → ThreeSort.Env (view H)) : Prop where
  n : ∀ j, Term Γ (fun x => ((s x).n j).val)
  r : ∀ j, Term Γ (fun x => ((s x).r j).val)
  f : ∀ j, Readable Γ (fun x => (s x).f j)

theorem Dynamic.bind {s : X → ThreeSort.Env (view H)} (h : Dynamic Γ s) (k : Kind) :
    Dynamic (up Γ (code H k)) (fun p => (s p.1).bind k p.2) := by
  have old (j) : Readable (up Γ (code H k)) (fun p => (s p.1).f j) :=
    fun _ m x l => h.f j _ ((Map.fst _ _).trans m) x l
  cases k
  · refine ⟨?_,fun j => (h.r j).fst _,old⟩
    rintro (_|j)
    · exact Term.snd _ _
    exact (h.n j).fst _
  refine ⟨fun j => (h.n j).fst _,?_,old⟩
  rintro (_|j)
  · exact Term.snd _ _
  exact (h.r j).fst _

theorem bounded (w : AllReals V d) (p : Low) {s : X → ThreeSort.Env (view H)}
    (h : Dynamic Γ s) : Def V Γ (fun x => p.eval (s x)) := by
  induction p generalizing X with
  | eq i j => exact (Def.eq (h.n i) (h.n j)).congr (fun _ => Subtype.val_inj)
  | rel p i j => exact tests H p (x:=fun a => (s a).n i) (y:=fun a => (s a).n j) (h.n i) (h.n j)
  | mem i j => exact Def.mem (h.n i) (h.r j)
  | elem i j => exact h.f j id (Map.refl Γ) (fun a => (s a).r i) (h.r i)
  | neg _ ih => exact (ih h).neg
  | and _ _ ih jh => exact (ih h).and (jh h)
  | all k _ ih => exact (ih (h.bind k)).all (bound H w k)

theorem exNum (H : HeadData V) {P : X → Num V → Prop}
    (a : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ i : Y → Num V, Term Δ (fun y => (i y).val) → Def V Δ (fun y => P (π y) (i y))) :
    Def V Γ (fun x => ∃ i, P x i) :=
  (a Prod.fst (Map.fst Γ BoundedDef.nat) Prod.snd (Term.snd _ _)).ex (BoundedDef.numbers H)

theorem exReal (w : AllReals V d) {P : X → RealSort V → Prop}
    (a : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ i : Y → RealSort V, Term Δ (fun y => (i y).val) → Def V Δ (fun y => P (π y) (i y))) :
    Def V Γ (fun x => ∃ i, P x i) :=
  (a Prod.fst (Map.fst Γ (fun z : RealSort V => z.val)) Prod.snd (Term.snd _ _)).ex
    (show ∀ u, Mem V u d ↔ ∃ y : RealSort V, y.val=u from fun u =>
      (w u).trans ⟨fun v => ⟨⟨u,v⟩,rfl⟩,by rintro ⟨z,rfl⟩;exact z.property⟩)

theorem family_exists (H : HeadData V) (w : AllReals V d) {P : RealSort V → Prop}
    (p : Def V {fun z : RealSort V => z.val} P) :
    ∃ F : FamilySort V, ∀ x : RealSort V, Mem V x.val F.val ↔ P x := by
  obtain ⟨u,a,h⟩ := p.separate H d (fun x => (w _).mpr x.property)
  exact ⟨⟨u,fun _ m => (w _).mp (a _ m)⟩,h⟩

variable (B : Local.Ground (view H))

theorem before_small (w : AllReals V d) (E : RealSort V)
    (a : Term Γ (fun x => (i' x).val)) (b : Term Γ (fun x => (j' x).val)) :
    Def V Γ (fun x => Before B E (i' x) (j' x)) := by
  obtain ⟨F⟩ := (view H).fam
  let s := fun x : X => (⟨cons (fun _ => j' x) (i' x),fun _ => E,fun _ => F⟩ : ThreeSort.Env (view H))
  have u : Uses Γ s := by
    refine ⟨?_,fun _ => Term.const E.val,fun _ => Term.const F.val⟩
    rintro (_|j)
    · exact a
    exact b
  exact (bounded_low w (Syntax.edge 0 0 1) u).congr (fun x => Syntax.edge_eval B 0 0 1 (s x))

theorem address_small (w : AllReals V d)
    (a : Term Γ (fun x => (i' x).val)) (b : Term Γ (fun x => (x' x).val))
    (c : Term Γ (fun x => (y' x).val)) :
    Def V Γ (fun x => address B (i' x) (x' x) = y' x) := by
  obtain ⟨F⟩ := (view H).fam
  let s := fun x : X => (⟨cons (cons (fun _ => i' x) B.one) B.zero,
    cons (fun _ => y' x) (x' x),fun _ => F⟩ : ThreeSort.Env (view H))
  have u : Uses Γ s := by
    refine ⟨?_,?_,fun _ => Term.const F.val⟩
    · rintro (_|_|j)
      · exact Term.const B.zero.val
      · exact Term.const B.one.val
      exact a
    rintro (_|j)
    · exact b
    exact c
  exact (bounded_low w (Syntax.tagged 0 1 2 0 1) u).congr
    (fun x => Syntax.tagged_eval B 0 1 2 0 1 (s x) rfl rfl)

#print axioms bounded
#print axioms address_small
#print axioms before_small
end GapStudy.GapNext.Weak

