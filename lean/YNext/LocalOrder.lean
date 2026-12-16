import YNext.Route

/-! Distinct least-branch paths cannot cross. The smaller branch survives
as a proper physical prefix of *every* later target in the larger branch. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

variable {P Q G H : Panel}

namespace Route

theorem unique (r : Route P s Q) (u : Route P s G) : Q=G := by
  induction r generalizing G with
  | here P =>
    cases u with
    | here => rfl
    | move ne x _ => exact (x.bound.not_gt (YCompare.lower_child ne _)).elim
  | @move P s Q ne x rest ih =>
    cases u with
    | here => exact (x.bound.not_gt (YCompare.lower_child ne _)).elim
    | move ne' y sub =>
      rw [←x.unique y] at sub
      exact ih sub

theorem survives {ne : P.term.val.values≠[]} {x : Index s (child P.term)}
    (r : Route ((P.next ne).run x.n) s Q) (m : ℕ) (l : m<x.n) :
    ((P.next ne).run m).Extends Q ∧ ((P.next ne).run m).term≠Q.term := by
  have e : rho ((P.next ne).run m).term<rho s := by rw [(P.next ne).term];exact x.early m l
  exact ⟨r.keeps ((P.next ne).ordered l.le) e.le, by
    rw [r.term];exact fun a => e.ne (congrArg rho a)⟩

theorem earlier {ne : P.term.val.values≠[]} {x : Index s (child P.term)}
    (r : Route ((P.next ne).run x.n) s Q) (m : ℕ) (l : m<x.n) :
    Shift.R ((P.next ne).run m).out<Shift.R Q.out :=
  (r.survives (x:=x) m l).1.strict (r.survives (x:=x) m l).2

theorem lt (r : Route P s Q) (u : Route P t G) (l : rho s<rho t) :
    Shift.R Q.out<Shift.R G.out := by
  induction r generalizing G t with
  | here P => exact (l.not_ge u.upper).elim
  | @move P s Q ne x rest ih =>
    cases u with
    | here => exact rest.bound.trans_lt ((P.next ne).decreases _)
    | move ne' y sub =>
      rcases (x.mono y l.le).eq_or_lt with e|e
      · rw [←e] at sub
        exact ih sub l
      exact rest.bound.trans_lt (sub.earlier (x:=y) _ e)

theorem iff_lt (r : Route P s Q) (u : Route P t G) :
    Shift.R Q.out<Shift.R G.out ↔ rho s<rho t := by
  refine ⟨?_,r.lt u⟩
  intro v
  rcases lt_trichotomy (rho s) (rho t) with a|a|a
  · exact a
  · have h := rho_inj a
    subst t
    exact (v.ne (by rw [r.unique u])).elim
  exact ((u.lt r a).not_ge v.le).elim

theorem equal (r : Route P s Q) (u : Route P t G) : Q.out=G.out ↔ s=t := by
  constructor
  · intro e
    have z := congrArg Shift.R e
    exact rho_inj (le_antisymm
      (le_of_not_gt (fun q => (u.lt r q).ne z.symm))
      (le_of_not_gt (fun q => (r.lt u q).ne z)))
  · rintro rfl
    rw [r.unique u]

end Route

#print axioms Route.survives
#print axioms Route.iff_lt
end YNext.Book
