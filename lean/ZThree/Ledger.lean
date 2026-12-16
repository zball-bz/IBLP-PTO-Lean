import ZThree.Cumulative

/-! Three disjoint columns of the actual family code record births,
membership and the intrinsic linear order. -/
namespace GapStudy.ThreeSort.Local.Ledger
open Production Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {H : Height B}
    {X : Type} {Γ : Ctx M X}
    {S : X → M.R → Prop} {A : X → View M} {V : X → M.R → View M}
    {p q : X → M.R} {f : X → M.F}
    {i j : M.R}

noncomputable section
def live (B : Alphabet M) (x : M.R) := B.pair (B.numeral B.zero) x
def hit (B : Alphabet M) (x y : M.R) := B.pair (B.numeral B.one) (B.pair x y)
def early (B : Alphabet M) (x y : M.R) := B.pair (B.numeral (B.succ B.one)) (B.pair x y)

def write (B : Alphabet M) (S : View M) (z : M.R) :=
  (∃ x, live B x = z ∧ S.has x) ∨
  (∃ x y, hit B x y = z ∧ S.mem x y) ∨
  (∃ x y, early B x y = z ∧ S.lt x y)

def parse (B : Alphabet M) (r : M.R → Prop) : View M :=
  ⟨fun x => r (live B x),fun x y => r (hit B x y),fun x y => r (early B x y)⟩

def row (B : Alphabet M) (F : M.F) (i : M.R) := parse B (B.edge F i)

theorem live_inj {x y} (p : live B x = live B y) : x=y := (B.pair_eq p).2
theorem hit_inj {x y a b} (p : hit B x y = hit B a b) : x=a ∧ y=b := B.pair_eq (B.pair_eq p).2
theorem early_inj {x y a b} (p : early B x y = early B a b) : x=a ∧ y=b :=
  B.pair_eq (B.pair_eq p).2

theorem hit_ne_live {x y a} : hit B x y ≠ live B a :=
  fun e => B.ar.succ_ne _ (B.numeral_inj (B.pair_eq e).1)
theorem early_ne_live {x y a} : early B x y ≠ live B a :=
  fun e => B.ar.succ_ne _ (B.numeral_inj (B.pair_eq e).1)
theorem early_ne_hit {x y a b} : early B x y ≠ hit B a b :=
  fun e => B.ar.succ_ne _ (B.ar.succ_inj (B.numeral_inj (B.pair_eq e).1))

theorem parse_write (B : Alphabet M) (W : View M) : parse B (write B W) = W := by
  have a : (fun x => write B W (live B x)) = W.has := by
    funext x
    apply propext
    constructor
    · rintro (⟨_,e,h⟩|⟨_,_,e,_⟩|⟨_,_,e,_⟩)
      · exact live_inj e ▸ h
      · exact (hit_ne_live e).elim
      exact (early_ne_live e).elim
    exact fun h => .inl ⟨_,rfl,h⟩
  have b : (fun x y => write B W (hit B x y)) = W.mem := by
    funext x y
    apply propext
    constructor
    · rintro (⟨_,e,_⟩|⟨_,_,e,h⟩|⟨_,_,e,_⟩)
      · exact (hit_ne_live e.symm).elim
      · obtain ⟨rfl,rfl⟩ := hit_inj e
        exact h
      exact (early_ne_hit e).elim
    exact fun h => .inr (.inl ⟨_,_,rfl,h⟩)
  have c : (fun x y => write B W (early B x y)) = W.lt := by
    funext x y
    apply propext
    constructor
    · rintro (⟨_,e,_⟩|⟨_,_,e,_⟩|⟨_,_,e,h⟩)
      · exact (early_ne_live e.symm).elim
      · exact (early_ne_hit e.symm).elim
      obtain ⟨rfl,rfl⟩ := early_inj e
      exact h
    exact fun h => .inr (.inr ⟨_,_,rfl,h⟩)
  unfold parse
  rw [a,b,c]

theorem write_def (B : Alphabet M) (v : View.Visible Γ A) (d : Term Γ.real q) :
    Simple Γ (fun w => write B (A w) (q w)) := by
  refine Simple.or (exR ?_) (Simple.or (exR ?_) (exR ?_))
  · intro Y Δ π m x h
    exact (((Real.const _).pair B (real h)).eq (real (m.real d))).and (v.has.test m h)
  · intro Y Δ π m x h
    refine exR ?_
    intro Z Θ ρ n y t
    let k := m.trans n
    exact (((Real.const _).pair B ((real (n.real h)).pair B (real t))).eq (real (k.real d))).and
      (v.mem.test k (n.real h) t)
  intro Y Δ π m x h
  refine exR ?_
  intro Z Θ ρ n y t
  let k := m.trans n
  exact (((Real.const _).pair B ((real (n.real h)).pair B (real t))).eq (real (k.real d))).and
    (v.lt.test k (n.real h) t)

theorem row_def (B : Alphabet M) (d : Term Γ.fam f) (h : Term Γ.real p) :
    View.Visible Γ (fun z => row B (f z) (p z)) := by
  constructor
  · constructor
    intro Y Δ π m x v
    exact (real (m.real h)).edge B ((Real.const _).pair B (real v)) (m.fam d)
  · constructor
    intro Y Δ π m x y v w
    exact (real (m.real h)).edge B ((Real.const _).pair B ((real v).pair B (real w))) (m.fam d)
  constructor
  intro Y Δ π m x y v w
  exact (real (m.real h)).edge B ((Real.const _).pair B ((real v).pair B (real w))) (m.fam d)

theorem rows (B : Alphabet M) (F : M.F) : VisibleRows (row B F) :=
  fun h => row_def B (Term.const _) h

theorem aggregate_def (d : One Γ S)
    (v : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ {j}, Term Δ.real j → View.Visible Δ (fun z => V (π z) (j z))) :
    View.Visible Γ (fun z => aggregate (S z) (V z)) := by
  constructor
  · constructor
    intro Y Δ π m x s
    refine exR ?_
    intro Z Θ ρ n i a
    let t := m.trans n
    exact (d.test t a).and ((v _ t a).has.eval (n.real s))
  · constructor
    intro Y Δ π m x y s u
    refine exR ?_
    intro Z Θ ρ n i a
    let t := m.trans n
    exact (d.test t a).and ((v _ t a).mem.eval (n.real s) (n.real u))
  constructor
  intro Y Δ π m x y s u
  refine exR ?_
  intro Z Θ ρ n i a
  let t := m.trans n
  exact (d.test t a).and ((v _ t a).lt.eval (n.real s) (n.real u))

theorem aggregate_fixed {V : M.R → View M} {S : M.R → Prop}
    (p : Unary (M:=M) S) (v : VisibleRows V) : View.Defined (aggregate S V) :=
  (aggregate_def (V:=fun _ : Unit => V) (Γ:=null M Unit) (One.fixed p)
    (fun _ _ _ h => v h)).atIndex ()

end
#print axioms parse_write
#print axioms aggregate_def
end GapStudy.ThreeSort.Local.Ledger
