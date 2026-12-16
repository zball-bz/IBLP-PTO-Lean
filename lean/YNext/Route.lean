import YNext.Choose

/-! A deterministic descent in the two trees simultaneously. Only the
least branch reaching the requested word is admissible at a turn. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


variable {P Q G H : Panel}

/-- A forward calculation ending at the indicated complete display. -/
inductive Route : Panel → GeneratedExpr → Panel → Prop
  | here (P : Panel) : Route P P.term P
  | move {P : Panel} {s : GeneratedExpr} {Q : Panel}
      (ne : P.term.val.values≠[]) (x : Index s (child P.term))
      (tail : Route ((P.next ne).run x.n) s Q) : Route P s Q

theorem panelWF : WellFounded (fun p q : Panel => GeneratedLt p.term q.term) :=
  InvImage.wf Panel.term generatedOrder.wf

theorem descend (P : Panel) (ne : P.term.val.values≠[]) (n : ℕ) :
    GeneratedLt ((P.next ne).run n).term P.term := by
  rw [(P.next ne).term]
  exact lex_lt.mp (YCompare.lower_child ne n)

local instance : WellFoundedRelation Panel := ⟨_,panelWF⟩

/-- The only tests in the algorithm are equality of finite words and
least-number search using the computable lexicographic decision. -/
def follow (P : Panel) (s : GeneratedExpr) (h : rho s≤rho P.term) :
    {Q // Route P s Q} := by
  if e : s.val.values=P.term.val.values then
    exact ⟨P,by rw [values_ext e];exact .here _⟩
  else
    have l : rho s<rho P.term := h.lt_of_ne (fun k => e (by rw [rho_inj k]))
    let x := branch P.term s l
    have ne := no_child l
    let y := follow ((P.next ne).run x.n) s (by rw [(P.next ne).term];exact x.bound)
    exact ⟨y.val,.move ne x y.property⟩
termination_by P
decreasing_by
  exact descend _ _ _

namespace Route
theorem term (r : Route P s Q) : Q.term=s := by
  induction r with
  | here => rfl
  | move _ _ _ ih => exact ih

theorem upper (r : Route P s Q) : rho s≤rho P.term := by
  cases r with
  | here => exact le_rfl
  | move ne x _ => exact x.bound.trans (YCompare.lower_child ne _).le

theorem path (r : Route P s Q) : Path P.out Q.out := by
  induction r with
  | here => exact .here _
  | @move P s Q ne x _ ih => exact (P.sound.down ((P.next ne).strict x.n)).1.trans ih

theorem bound (r : Route P s Q) : Shift.R Q.out≤Shift.R P.out := path_le P.sound r.path

theorem strict (r : Route P s Q) (l : rho s<rho P.term) : Shift.R Q.out<Shift.R P.out := by
  cases r with
  | here => exact (l.ne rfl).elim
  | move ne _ tail => exact tail.bound.trans_lt ((P.next ne).decreases _)

theorem keeps (r : Route P s Q) (p : G.Extends P) (l : rho G.term≤rho s) :
    G.Extends Q := by
  induction r with
  | here => exact p
  | @move P s Q ne x tail ih =>
    have v := l.trans_lt (x.bound.trans_lt (YCompare.lower_child ne _))
    exact ih ((P.next ne).retains p (fun h => v.ne (congrArg rho h)) x.n) l

theorem first (r : Route P s Q) (l : 0<size s) :
    0<size P.term ∧ P.part 0=Q.part 0 := by
  induction r with
  | here => exact ⟨l,rfl⟩
  | @move P s Q ne x tail ih =>
    obtain ⟨u,a⟩ := ih l
    rw [(P.next ne).term] at u
    have w := shorter u
    exact ⟨by omega, ((P.next ne).oldPart _ 0 (by omega)).symm.trans a⟩

end Route

#print axioms follow
#print axioms Route.keeps
#print axioms Route.first
end YNext.Book
