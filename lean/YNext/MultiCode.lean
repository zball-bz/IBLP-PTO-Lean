import YNext.MultiCost

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m}


def tuple (B : Case n) : (k : ℕ)→(Fin k→Ord B)→B.O
  | 0, _ => digit B 0
  | k+1, xs => box (ordCode B (xs 0)) (tuple B k (xs ∘ Fin.succ))

theorem tuple_inj (B : Case n) (k : ℕ) : Injective (tuple B k) := by
  induction k with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ k ih =>
    intro a b h
    rw [tuple,tuple] at h
    obtain ⟨e,y⟩ := box_same h
    exact funext (Fin.cases (ord_inj B e) fun i => congrFun (ih y) i)

omit [Dimension B] in
theorem tuple_code {k : ℕ} {f : Y→Fin k→Ord B}
    (p : ∀ i, Place B Γ (fun y => f y i)) :
    Object B Γ (fun y => tuple B k (f y)) := by
  induction k with
  | zero => exact object_const _
  | succ k ih =>
    simp only [tuple]
    exact code_box (code_ord (p 0)) (ih (f:=fun y => f y ∘ Fin.succ) (fun i => p _))

variable {t z₀ : Y→Moment B m}
def packet (p : Moment B m) :=
  box (box (ordCode B p.owner) (digit B p.band.val))
    (box (tuple B (dim B) (ofLex p.digit)) (digit B p.slot.val))

theorem packet_inj : Injective (packet (B:=B) (m:=m)) := by
  intro a b h
  obtain ⟨v,w⟩ := box_same h
  obtain ⟨c,d⟩ := box_same v
  obtain ⟨e,f⟩ := box_same w
  have g := ord_inj B c
  have l := Fin.ext (digit_inj B d)
  have t := ofLex.injective (tuple_inj B _ e)
  have p := Fin.ext (digit_inj B f)
  cases a;cases b;congr

def emptyTag (B : Case n) [Dimension B] (m : ℕ) : Moment B (m+1) :=
  ⟨brim B,0,high B,0⟩

def tag (B : Case n) [Dimension B] (m : ℕ) : B.O→Moment B (m+1) := invAt packet (emptyTag B m)

@[simp] theorem packet_tag (x : Moment B (m+1)) : tag B m (packet x)=x :=
  read_at packet_inj _ _

theorem send (p : Seen B Γ t) : Object B Γ (fun y => packet (t y)) := by
  refine makeObj ?_
  intro Z Δ π d u h
  refine (p.comp d).cases (P:=fun z i j =>
    box (box (ordCode B (t (π z)).owner) (digit B i.val))
      (box (tuple B (dim B) (ofLex (t (π z)).digit)) (digit B j.val))=u z) ?_
  intro i j
  exact equal (code_box
    (code_box (code_ord (d.point p.owner)) (object_const _))
    (code_box (tuple_code (f:=fun z => ofLex (t (π z)).digit) (fun i => d.point (p.digit i))) (object_const _))) h


theorem recover (a : Object B Γ u) (m : ℕ) :
    Seen B Γ (fun y => tag B m (u y)) := by
  let v := fun y => tag B m (u y)
  have r : ∀ {Z : Type} {Δ : Set (Z→B.U)} {π : Z→Y}, Map B.H Δ Γ π →
      ∀ t : Z→Moment B (m+1), Seen B Δ t → Def B.H Δ (fun z => v (π z)=t z) := by
    intro Z Δ π h t k
    have q : Def B.H Δ (fun z => ∃ j : Moment B (m+1), packet j=u (π z)) :=
      exMoment (fun _ e _ d => equal (send d) (a.comp _ (h.trans e)))
    exact ((equal (send k) (a.comp _ h)).or (q.neg.and (same (Seen.fixed _) k))).congr
      (fun _ => (inv_test packet_inj (emptyTag B m) _ _).symm)
  have calcProv (Q : Moment B (m+1)→Prop)
      (g : ∀ {J : Type} {Θ : Set (J→B.U)} (t : J→Moment B (m+1)), Seen B Θ t →
        Def B.H Θ (fun j => Q (t j))) : Def B.H Γ (fun y => Q (v y)) := by
    have d : Def B.H Γ (fun y => ∃ t, v y=t ∧ Q t) :=
      exMoment (fun _ h t k => (r h t k).and (g t k))
    exact d.congr (fun _ => by simp)
  constructor
  · refine makeOrd ?_
    intro Z Δ π h p e
    have d : Def B.H Δ (fun z => ∃ t, v (π z)=t ∧ t.owner=p z) :=
      exMoment (fun _ b t g => (r (h.trans b) t g).and (Eval.axis_eq g.owner (b.point e)))
    exact d.congr (fun _ => by simp [v])
  · intro i
    refine makeOrd ?_
    intro Z Δ π h p e
    have d : Def B.H Δ (fun z => ∃ t, v (π z)=t ∧ ofLex t.digit i=p z) :=
      exMoment (fun _ b t g => (r (h.trans b) t g).and (Eval.axis_eq (g.digit i) (b.point e)))
    exact d.congr (fun _ => by simp [v])
  · intro i;exact calcProv (fun t => t.band=i) (fun _ j => j.band i)
  intro i;exact calcProv (fun t => t.slot=i) (fun _ j => j.phase i)


#print axioms packet_inj
#print axioms recover
end
end YNext.Inside.Language.Multi
