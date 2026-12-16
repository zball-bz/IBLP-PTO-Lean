import StrongUpper.Expr

/-! A key is a Kuratowski pair of an old ordinal and an old
payload. Older phases are all available, the current phase is
strictly clipped to the preceding ordinals. -/
namespace GapStudy.GapNext.StrongUpper
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map)
open BoundedDef (up)
open scoped Classical
noncomputable section
variable {B : Scene} {m n : ℕ}
variable {Y Z J : Type} {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
open Language
open Inner (Unary Relation)
open _root_.GapStudy.GapNext.StrongUpper.Clock (Stage mark slot)
variable {x y z : Y→B.O} {i j : Fin m} {a b c t u v w : B.O} {π : Z→Y}

abbrev stamp (t : Stage B) := HeadClock.obj B.H t
def key (t : Stage B) (a : B.O) := box (stamp t) a

theorem key_eq {p q : Stage B} (e : key p a=key q b) : p=q ∧ a=b := by
  obtain ⟨u,v⟩ := box_same e
  exact ⟨HullTriangle.mark_inj (congrArg (fun y : B.O => y.val) u),v⟩

abbrev Time (B : Scene) (Γ : Set (Y→B.U)) (o : Y→Stage B) := Term B.H Γ (mark B ∘ o)

theorem period {o : Y→Stage B} (u : Time B Γ o) : Object B Γ (stamp ∘ o) :=
  object u

theorem key_obj {o : Y→Stage B} (u : Time B Γ o) (v : Object B Γ x) :
    Object B Γ (fun y => key (o y) (x y)) := code_box (period u) v

theorem exStage {P : Y→Stage B→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ o : Z→Stage B, Time B Δ o → Def B.H Δ (fun z => P (π z) (o z))) :
    Def B.H Γ (fun z => ∃ i, P z i) :=
  (d Prod.fst (Map.fst _ _ (mark B)) Prod.snd (Term.snd _ _ _)).ex (Clock.cover B)

theorem allStage {P : Y→Stage B→Prop}
    (d : ∀ {Z : Type} {Δ : Set (Z→B.U)} (π : Z→Y), Map B.H Δ Γ π →
      ∀ o : Z→Stage B, Time B Δ o → Def B.H Δ (fun z => P (π z) (o z))) :
    Def B.H Γ (fun z => ∀ i, P z i) :=
  (d Prod.fst (Map.fst _ _ (mark B)) Prod.snd (Term.snd _ _ _)).all (Clock.cover B)

def clip (R : Table B m) (i : Fin m) (t : B.O) : Table B m :=
  fun j z => (j < i ∨ j=i ∧ ∃ q x, key q x=z ∧ Mem B.rel (stamp q) t) ∧ R j z

theorem clip_key (R : Table B m) (i j : Fin m) (p q : Stage B) (a : B.O) :
    clip R i (stamp p) j (key q a) ↔ Clock.Before (j,q) (i,p) ∧ R j (key q a) := by
  refine and_congr (or_congr Iff.rfl (and_congr Iff.rfl ?_)) Iff.rfl
  exact ⟨fun ⟨_,_,e,l⟩ => (key_eq e).1 ▸ l,fun l => ⟨q,a,rfl,l⟩⟩

theorem clip_known {R : Y → Table B m} (d : Known B Γ R) (i : Fin m) (v : Object B Γ x) :
    Known B Γ (fun y => clip (R y) i (x y)) := by
  intro Z Δ π h j z w
  refine Def.and ((Def.constProp B.H (j < i)).or ((Def.constProp B.H (j=i)).and ?_))
    (d π h j z w)
  refine exStage ?_
  intro J Θ ρ k q m
  refine exObj ?_
  intro L Λ σ l u p
  have f := k.trans l
  exact (equal (code_box ((period m).comp _ l) p) (w.comp _ f)).and
    (member ((period m).comp _ l) (v.comp _ (h.trans f)))

def flatten (R : Clock.Oracle B m) : Table B m :=
  fun i y => ∃ t x, key t x=y ∧ R (i,t) x

theorem flatten_key (R : Clock.Oracle B m) (i : Fin m) (t : Stage B) (x : B.O) :
    flatten R i (key t x) ↔ R (i,t) x := by
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨b,y,e,h⟩
  obtain ⟨rfl,rfl⟩ := key_eq e
  exact h

theorem flatten_known {R : Y → Clock.Oracle B m} (d : Clock.Known B Γ R) :
    Known B Γ (fun y => flatten (R y)) := by
  intro Z Δ π h i z w
  refine exStage ?_
  intro J Θ ρ k q a
  let l := Map.fst B.H Θ (slot B)
  let p := Term.snd B.H Θ (slot B)
  exact ((equal (code_box ((period a).comp _ l) (object p)) (w.comp _ (k.trans l))).and
    (d _ (h.trans (k.trans l)) i _ _ (a.fst _) p)).ex (Local.olds B.H)

theorem guarded (R : Clock.Oracle B m) (i : Fin m) (t : Stage B) :
    flatten (Clock.Guard R (i,t))=clip (flatten R) i (stamp t) := by
  funext j y
  apply propext
  by_cases h : ∃ q x, key q x=y
  · obtain ⟨q,x,rfl⟩ := h
    rw [clip_key,flatten_key,flatten_key];rfl
  exact iff_of_false (fun ⟨_,_,e,_⟩ => h ⟨_,_,e⟩)
    (fun ⟨_,_,_,e,_⟩ => h ⟨_,_,e⟩)

#print axioms clip_known
#print axioms flatten_known
#print axioms guarded
end
end GapStudy.GapNext.StrongUpper
