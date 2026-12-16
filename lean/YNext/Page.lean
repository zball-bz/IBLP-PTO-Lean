import YNext.NextWord
import YCompare.Iso

/-! A finite-root translation with its verified minimum-above decoder.
The ordinary graph comparison is lexicographic on the actual row keys. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


structure Page where
  top : GeneratedExpr
  write : (s : GeneratedExpr) → rho s≤rho top → Diagram
  valid : ∀ s h, Path D (write s h)
  strict : ∀ {s t} h k, rho s<rho t → Shift.R (write s h)<Shift.R (write t k)
  read : (X : Diagram) → Path D X → Shift.R X≤Shift.R (write top le_rfl) →
    {s : GeneratedExpr // rho s≤rho top ∧
      ∀ t k, rho s≤rho t ↔ Shift.R X≤Shift.R (write t k)}

namespace Page
variable (p : Page)

def endAt := p.write p.top le_rfl

theorem end_ok : Path D p.endAt := p.valid _ _

theorem le {a : rho s≤rho p.top} {b : rho t≤rho p.top} (l : rho s≤rho t) :
    Shift.R (p.write s a)≤Shift.R (p.write t b) := by
  rcases l.eq_or_lt with e|e
  · have := rho_inj e;subst t;exact le_rfl
  exact (p.strict _ _ e).le

theorem high (s : GeneratedExpr) (b : rho s≤rho p.top) :
    Shift.R (p.write s b)≤Shift.R p.endAt := p.le b

theorem read_eq (s : GeneratedExpr) (b : rho s≤rho p.top) :
    (p.read (p.write s b) (p.valid s b) (p.high s b)).val=s := by
  let y := p.read (p.write s b) (p.valid s b) (p.high s b)
  have h := (y.property.2 s b).mpr le_rfl
  have k := (y.property.2 y.val y.property.1).mp le_rfl
  exact rho_inj (le_antisymm h (le_of_not_gt (fun l => (p.strict _ _ l).not_ge k)))

end Page

namespace Panel
variable (P : Panel)

theorem follow_root : (follow P P.term le_rfl).val=P :=
  (follow P P.term le_rfl).property.unique (.here _)

def page : Page where
  top := P.term
  write s h := (follow P s h).val.out
  valid _ _ := Panel.valid_out _
  strict := by
    intro s t h k l
    exact (follow P s h).property.lt (follow P t k).property l
  read X u h := by
    rw [P.follow_root] at h
    let q := unwind P X u h
    exact ⟨q.val.term,q.property.own.upper,
      fun t k => q.property.iff_le (follow P t k).property⟩

theorem end_page : P.page.endAt=P.out :=
  congrArg Panel.out P.follow_root

theorem written (s : GeneratedExpr) (h : rho s≤rho P.page.top) :
    ∃ Q, Route P s Q ∧ Q.out=P.page.write s h := ⟨_,(follow P s h).property,rfl⟩

end Panel

#print axioms Panel.page
#print axioms Page.read_eq
end YNext.Book
