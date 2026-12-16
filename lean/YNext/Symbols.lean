import YNext.Pick

/-! Ordinal storage uses an explicit extra symbol for the height.
All records live in the old part, even when a digit is the height
itself. No large element is used as an old object. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare Bare.Endpoint
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage mark Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}


variable {W X : Type}

def invAt (f : W→X) (d : W) (x : X) :=
  if h : ∃ i, f i=x then h.choose else d

theorem read_at {f : W→X} (h : Injective f) (d i : W) : invAt f d (f i)=i := by
  have p : ∃ j, f j=f i := ⟨_,rfl⟩
  rw [invAt,dif_pos p]
  exact h p.choose_spec

theorem inv_test {f : W→X} (h : Injective f) (d i : W) (x : X) :
    invAt f d x=i ↔ f i=x ∨ (¬∃ j, f j=x) ∧ d=i := by
  by_cases p : ∃ j,f j=x
  · obtain ⟨j,rfl⟩ := p
    rw [read_at h]
    exact ⟨fun e => .inl (congrArg f e.symm),
      fun z => (h (z.resolve_right (fun e => e.1 ⟨_,rfl⟩))).symm⟩
  rw [invAt,dif_neg p]
  exact ⟨fun e => .inr ⟨p,e⟩,fun e => (e.resolve_left (fun q => p ⟨_,q⟩)).2⟩

def asNum (u : B.O) := invAt B.number B.raw.zero u

@[simp] theorem read_num (i : B.N) : asNum (B.number i)=i :=
  read_at (OldInduction.old_inj B.H) _ i

theorem code_num (a : Object B Γ u) : Number B Γ (fun z => asNum (u z)) := by
  refine makeNum ?_
  intro Z Δ π p y b
  have w : Def B.H Δ (fun z => ∃ i, B.number i=u (π z)) :=
    exNum (fun _ k _ h => equal (numeral h) (a.comp _ (p.trans k)))
  exact ((equal (numeral b) (a.comp _ p)).or (w.neg.and
    (Eval.num_eq (num_const B.raw.zero) b))).congr
      (fun _ => (inv_test (OldInduction.old_inj B.H) _ _ _).symm)

def token (B : Case n) (p : Bool) : B.O :=
  B.number (if p then B.raw.S B.raw.zero else B.raw.zero)

theorem distinct (B : Case n) : token B true≠token B false := by
  intro e
  have q := OldInduction.old_inj B.H e
  letI := Canonical.numOrder B.H
  exact B.numbers.ne_zero _ q

def ordCode (B : Case n) (b : Ord B) : B.O :=
  if h : b<brim B then box (token B true) (HeadClock.obj B.H ⟨b,h⟩)
  else box (token B false) (null B)

theorem code_ord_small {b : Ord B} (l : b<brim B) :
    ordCode B b=box (token B true) (HeadClock.obj B.H ⟨b,l⟩) := dif_pos l

theorem code_top (B : Case n) : ordCode B (brim B)=box (token B false) (null B) :=
  dif_neg (lt_irrefl _)

theorem ord_inj (B : Case n) : Injective (ordCode B) := by
  intro a b e
  rcases (Canonical.le_height B.H a).lt_or_eq with l|rfl <;>
    rcases (Canonical.le_height B.H b).lt_or_eq with k|rfl
  · rw [code_ord_small l,code_ord_small k] at e
    exact congrArg Subtype.val (HeadClock.obj_inj B.H (box_same e).2)
  · rw [code_ord_small l,code_top] at e
    exact (distinct _ (box_same e).1).elim
  · rw [code_top,code_ord_small k] at e
    exact (distinct _ (box_same e).1.symm).elim
  rfl

def asOrd (u : B.O) := invAt (ordCode B) (brim B) u

@[simp] theorem read_ord (b : Ord B) : asOrd (ordCode B b)=b := read_at (ord_inj B) _ _

theorem written (a : Place B Γ b) (h : Object B Γ u) :
    Def B.H Γ (fun y => ordCode B (b y)=u y) := by
  have one : Def B.H Γ (fun y => ∃ q : Stage B, b y=q.val ∧
      box (token B true) (HeadClock.obj B.H q)=u y) := by
    refine Local.Triangle.exOrd ?_
    intro Z Δ π m q d
    have v : Object B Δ (HeadClock.obj B.H ∘ q) := object d
    have t : Place B Δ (fun x => (q x).val) := Eval.axis d
    exact (Eval.axis_eq (m.point a) t).and
      (equal (code_box (object_const _) v) (h.comp _ m))
  have last := (Eval.axis_eq a (Eval.constAxis (brim B))).and
    (equal (object_const (ordCode B (brim B))) h)
  apply (one.or last).congr
  intro y
  constructor
  · rintro (⟨q,g,l⟩|⟨g,l⟩)
    · rw [g,code_ord_small q.property];exact l
    rwa [g]
  intro t
  rcases (Canonical.le_height B.H (b y)).lt_or_eq with l|l
  · exact .inl ⟨⟨_,l⟩,rfl,(code_ord_small l).symm.trans t⟩
  exact .inr ⟨l,(congrArg _ l.symm).trans t⟩

theorem code_ord (a : Place B Γ b) : Object B Γ (fun y => ordCode B (b y)) :=
  makeObj (fun _ m _ h => written (m.point a) h)

theorem readOrd (a : Object B Γ u) : Place B Γ (fun z => asOrd (u z)) := by
  refine makeOrd ?_
  intro Z Δ π m b t
  have e : Def B.H Δ (fun z => ∃ y, ordCode B y=u (π z)) :=
    Local.exAxis (fun _ k _ h => written h (a.comp _ (m.trans k)))
  exact ((written t (a.comp _ m)).or (e.neg.and (Eval.axis_eq (Eval.constAxis _) t))).congr
    (fun _ => (inv_test (ord_inj B) _ _ _).symm)

#print axioms readOrd
end
end YNext.Inside.Language
