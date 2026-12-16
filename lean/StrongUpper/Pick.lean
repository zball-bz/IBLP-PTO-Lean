/- Adapted from the shared YNext/Pick.lean for arbitrary old
heads with the same named carrier and no arithmetic-truth oracle. -/
import StrongUpper.ReadSorts

/-! Total projections with a fixed default outside genuine records.
The test for uniqueness is bounded by the old carrier. -/
namespace GapStudy.GapNext.StrongUpper.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}


variable {W : Type}
def only (P : W→Prop) (v : W) := P v ∧ ∀ t, P t → t=v

def pick (alt : W) (P : W→Prop) := if h : ∃ v, only P v then h.choose else alt

theorem pick_is {alt t : W} {P : W→Prop} (e : only P t) : pick alt P=t := by
  have w : ∃ v, only P v := ⟨_,e⟩
  rw [pick,dif_pos w]
  exact e.2 _ w.choose_spec.1

theorem pick_test (alt t : W) (P : W→Prop) :
    pick alt P=t ↔ only P t ∨ (¬∃ v, only P v) ∧ alt=t := by
  by_cases w : ∃ v, only P v
  · rw [pick,dif_pos w]
    exact ⟨fun e => .inl (e ▸ w.choose_spec),fun g =>
      (g.resolve_right (fun q => q.1 w)).2 _ w.choose_spec.1⟩
  rw [pick,dif_neg w]
  exact ⟨fun e => .inr ⟨w,e⟩,fun g => (g.resolve_left (fun a => w ⟨_,a⟩)).2⟩

def old_pred (B : Scene) (Γ : Set (Y→B.U)) (P : Y→B.O→Prop) :=
  ∀ ⦃Z : Type⦄ ⦃Δ : Set (Z→B.U)⦄ (π : Z→Y), Map B.H Δ Γ π →
      ∀ v : Z→B.O, Object B Δ v → Def B.H Δ (fun z => P (π z) (v z))

theorem old_pred.single {P : Y→B.O→Prop} (d : old_pred B Γ P) :
    old_pred B Γ (fun y => only (P y)) := by
  intro Z Δ π e u a
  refine (d _ e _ a).and (allObj ?_)
  intro J Θ ρ h v b
  exact (d _ (e.trans h) _ b).imp (equal b (a.comp _ h))

def null (B : Scene) := B.number (B.tag 0)

theorem old_pred.get {P : Y→B.O→Prop} (d : old_pred B Γ P) :
    Object B Γ (fun y => pick (null B) (P y)) := by
  refine makeObj ?_
  intro Z Δ π e v b
  let T := fun z t => only (P (π z)) t
  have a : Def B.H Δ (fun z => ∃ t, T z t) :=
    exObj (fun _ g u t => d.single _ (e.trans g) _ t)
  exact ((d.single _ e _ b).or (a.neg.and (equal (object_const _) b))).congr
    fun _ => (pick_test _ _ _).symm

def box (u v : B.O) := HeadClock.NameCode.pair B.H u v
def fst (u : B.O) := pick (null B) (fun x => ∃ y, Graph.Pair B.rel u x y)
def snd (u : B.O) := pick (null B) (fun y => ∃ x, Graph.Pair B.rel u x y)
def atObj (u v : B.O) := pick (null B) (fun y => Graph.Entry B.rel u v y)
def natAt (u : B.O) (i : B.N) := atObj u (B.number i)

theorem box_spec (u v : B.O) : Graph.Pair B.rel (box u v) u v :=
  HeadClock.NameCode.pair_spec B.H _ _

@[simp] theorem first (u v : B.O) : fst (box u v)=u :=
  pick_is ⟨⟨_,box_spec u v⟩,fun _ a => (a.choose_spec.injective (box_spec u v)).1⟩

@[simp] theorem second (u v : B.O) : snd (box u v)=v :=
  pick_is ⟨⟨_,box_spec u v⟩,fun _ a => (a.choose_spec.injective (box_spec u v)).2⟩

theorem box_same {p q a b : B.O} (e : box p q=box a b) : p=a ∧ q=b :=
  (box_spec p q).injective (e.symm ▸ box_spec a b)

theorem code_box (a : Object B Γ u) (b : Object B Γ v) :
    Object B Γ (fun z => box (u z) (v z)) := by
  refine makeObj ?_
  intro Z Δ π h w k
  exact (pair_at k (a.comp _ h) (b.comp _ h)).congr
    (fun _ => ⟨fun p => Image.pair_unique B.H.model (box_spec ..) p,
      fun e => e ▸ box_spec _ _⟩)

theorem code_fst (a : Object B Γ u) : Object B Γ (fun z => fst (u z)) := by
  apply old_pred.get
  intro Z Δ π h y t
  exact exObj (fun _ j _ p => pair_at (a.comp _ (h.trans j)) (t.comp _ j) p)

theorem code_snd (a : Object B Γ u) : Object B Γ (fun z => snd (u z)) := by
  apply old_pred.get
  intro Z Δ π h y t
  exact exObj (fun _ j _ p => pair_at (a.comp _ (h.trans j)) p (t.comp _ j))

theorem code_at (a : Object B Γ u) (b : Object B Γ v) :
    Object B Γ (fun z => atObj (u z) (v z)) := by
  apply old_pred.get
  exact fun _ _ _ h _ t => entry (a.comp _ h) (b.comp _ h) t

theorem code_index (a : Object B Γ u) (i : Number B Γ x) :
    Object B Γ (fun z => natAt (u z) (x z)) := code_at a (numeral i)

#print axioms code_index
end
end GapStudy.GapNext.StrongUpper.Language
