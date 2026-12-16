import YNext.Symbols

/-! The complete four-coordinate marker has a uniquely decodable
old code, including its bounded slot and the two possible top fields. -/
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

variable {t z₀ : Y→Moment B m}

def digit (B : Case n) (m : ℕ) := B.number (Arith.number B.A m)

theorem digit_inj (B : Case n) : Injective (digit B) :=
  (OldInduction.old_inj B.H).comp (Arith.number_inj B.A)

def packet (p : Moment B m) :=
  box (box (ordCode B p.owner) (digit B p.band.val))
    (box (ordCode B p.digit) (digit B p.slot.val))

theorem packet_inj : Injective (packet (B:=B) (m:=m)) := by
  intro a b h
  obtain ⟨v,w⟩ := box_same h
  obtain ⟨c,d⟩ := box_same v
  obtain ⟨e,f⟩ := box_same w
  have g := ord_inj B c
  have l := Fin.ext (digit_inj B d)
  have t := ord_inj B e
  have p := Fin.ext (digit_inj B f)
  cases a;cases b;congr

def emptyTag (B : Case n) (m : ℕ) : Moment B (m+1) :=
  ⟨brim B,0,brim B,0,le_rfl⟩

def tag (B : Case n) (m : ℕ) : B.O→Moment B (m+1) := invAt packet (emptyTag B m)

@[simp] theorem packet_tag (x : Moment B (m+1)) : tag B m (packet x)=x :=
  read_at packet_inj _ _

theorem send (p : Seen B Γ t) : Object B Γ (fun y => packet (t y)) := by
  refine makeObj ?_
  intro Z Δ π d u h
  refine (p.comp d).cases (P:=fun z i j =>
    box (box (ordCode B (t (π z)).owner) (digit B i.val))
      (box (ordCode B (t (π z)).digit) (digit B j.val))=u z) ?_
  intro i j
  exact equal (code_box
    (code_box (code_ord (d.point p.owner)) (object_const _))
    (code_box (code_ord (d.point p.digit)) (object_const _))) h

theorem same (p : Seen B Γ t) (q : Seen B Γ z₀) :
    Def B.H Γ (fun y => t y=z₀ y) :=
  (equal (send p) (send q)).congr (fun _ => packet_inj.eq_iff)

theorem recover (a : Object B Γ u) (m : ℕ) :
    Seen B Γ (fun y => tag B m (u y)) := by
  let v := fun y => tag B m (u y)
  have r : ∀ {Z : Type} {Δ : Set (Z→B.U)} {π : Z→Y}, Map B.H Δ Γ π →
      ∀ t : Z→Moment B (m+1), Seen B Δ t → Def B.H Δ (fun z => v (π z)=t z) := by
    intro Z Δ π h t k
    have q : Def B.H Δ (fun z => ∃ j : Moment B (m+1), packet j=u (π z)) :=
      Clock.exMoment (fun _ e _ d => equal (send d) (a.comp _ (h.trans e)))
    exact ((equal (send k) (a.comp _ h)).or (q.neg.and (same (Seen.fixed _) k))).congr
      (fun _ => (inv_test packet_inj (emptyTag B m) _ _).symm)
  have calcProv (Q : Moment B (m+1)→Prop)
      (g : ∀ {J : Type} {Θ : Set (J→B.U)} (t : J→Moment B (m+1)), Seen B Θ t →
        Def B.H Θ (fun j => Q (t j))) : Def B.H Γ (fun y => Q (v y)) := by
    have d : Def B.H Γ (fun y => ∃ t, v y=t ∧ Q t) :=
      Clock.exMoment (fun _ h t k => (r h t k).and (g t k))
    exact d.congr (fun _ => by simp)
  constructor
  · refine makeOrd ?_
    intro Z Δ π h p e
    have d : Def B.H Δ (fun z => ∃ t, v (π z)=t ∧ t.owner=p z) :=
      Clock.exMoment (fun _ b t g => (r (h.trans b) t g).and (Eval.axis_eq g.owner (b.point e)))
    exact d.congr (fun _ => by simp [v])
  · refine makeOrd ?_
    intro Z Δ π h p e
    have d : Def B.H Δ (fun z => ∃ t, v (π z)=t ∧ t.digit=p z) :=
      Clock.exMoment (fun _ b t g => (r (h.trans b) t g).and (Eval.axis_eq g.digit (b.point e)))
    exact d.congr (fun _ => by simp [v])
  · intro i;exact calcProv (fun t => t.band=i) (fun _ j => j.band i)
  intro i;exact calcProv (fun t => t.slot=i) (fun _ j => j.phase i)

#print axioms packet_inj
#print axioms recover
end
end YNext.Inside.Language
