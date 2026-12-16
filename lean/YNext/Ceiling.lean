import YNext.Detect

/-! The local inverse is total on arbitrary physical diagrams below
a displayed root. It computes the least source word whose display
lies at or above the input, including when the input is skipped. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


variable {P Q G H T : Panel} {F : Family P}

theorem Panel.Extends.same (v : P.Extends Q) (h : P.term=Q.term) :
    P.out=Q.out := by
  rw [Panel.out,Panel.out,←h]
  split
  · rfl
  exact v.saved _ (by omega)

namespace Route

theorem lower (r : Route P s Q) (u : Route P t G) (l : rho s≤rho t) :
    Shift.R Q.out≤Shift.R G.out := by
  rcases l.eq_or_lt with e|e
  · rw [(r.equal u).mpr (rho_inj e)]
  exact (r.lt u e).le

theorem back (r : Route P s Q) (u : Route P t G) (l : Shift.R Q.out≤Shift.R G.out) :
    rho s≤rho t := le_of_not_gt (fun v => (u.lt r v).not_ge l)

/-- Every preserved column prefix is itself attained by greedy reading. -/
theorem attain (u : G.Extends P) : ∃ T, Route P G.term T ∧ T.out=G.out := by
  obtain ⟨T,r⟩ := follow P G.term (rho_prefix u.words)
  exact ⟨T,r,((r.keeps u le_rfl).same r.term.symm).symm⟩

theorem under (r : Route P s Q) (u : G.Extends P) (l : Shift.R G.out<Shift.R Q.out) :
    rho G.term<rho s := by
  obtain ⟨T,v,e⟩ := attain u
  rw [←e] at l
  exact (v.iff_lt r).mp l
end Route

structure Ceiling (P : Panel) (X : Diagram) (Q : Panel) : Prop where
  own : Route P Q.term Q
  enough : Shift.R X≤Shift.R Q.out
  least : ∀ {t : GeneratedExpr} {T}, Route P t T → Shift.R X≤Shift.R T.out → rho Q.term≤rho t

namespace Ceiling

theorem top (u : Shift.R X≤Shift.R P.out)
    (h : ∀ ne, ¬(P.next ne).Covers X) : Ceiling P X P := by
  refine ⟨.here _,u,?_⟩
  intro t T r a
  cases r with
  | here => exact le_rfl
  | move ne x tail => exact (h ne ⟨x.n,a.trans tail.bound⟩).elim

theorem early {ne : P.term.val.values≠[]} {w : (P.next ne).Turn X}
    (g : Ceiling ((P.next ne).run w.n) X Q) (m : ℕ) (l : m<w.n) :
    rho (child P.term m)<rho Q.term := by
  rw [←(P.next ne).term m]
  exact g.own.under ((P.next ne).ordered l.le) ((w.early _ l).trans_le g.enough)

theorem lift {ne : P.term.val.values≠[]} {w : (P.next ne).Turn X}
    (g : Ceiling ((P.next ne).run w.n) X Q) : Ceiling P X Q := by
  have u : rho Q.term≤rho (child P.term w.n) := by
    rw [←(P.next ne).term]
    exact g.own.upper
  let x : Index Q.term (child P.term) := ⟨w.n,u,g.early (w:=w)⟩
  have r : Route P Q.term Q := .move ne x g.own
  refine ⟨r,g.enough,?_⟩
  intro t T z a
  cases z with
  | here => exact r.upper
  | move v y tail =>
    rcases lt_trichotomy y.n w.n with e|e|e
    · exact ((w.early _ e).not_ge (a.trans tail.bound)).elim
    · rw [e] at tail
      exact g.least tail a
    exact u.trans (y.early _ e).le

theorem iff_le (b : Ceiling P X Q) (a : Route P t T) :
    rho Q.term≤rho t ↔ Shift.R X≤Shift.R T.out :=
  ⟨fun l => b.enough.trans (b.own.lower a l),b.least a⟩

theorem exact_word (b : Ceiling P G.out Q) (a : Route P t G) : Q.term=t :=
  rho_inj (le_antisymm (b.least a le_rfl) (a.back b.own b.enough))

end Ceiling

local instance : WellFoundedRelation Panel := ⟨_,panelWF⟩

def unwind (P : Panel) (X : Diagram) (u : Path D X) (l : Shift.R X≤Shift.R P.out) :
    {Q // Ceiling P X Q} := by
  if e : P.term.val.values=[] then
    exact ⟨P,.top l (fun ne => (ne e).elim)⟩
  else
    match P.detect e u with
    | .isFalse a => exact ⟨P,.top l (fun _ => a)⟩
    | .isTrue a =>
      let w := (P.next e).find u a
      let z := unwind ((P.next e).run w.n) X u w.bound
      exact ⟨z.val,.lift (w:=w) z.property⟩
termination_by P
decreasing_by exact descend _ _ _

#print axioms unwind
#print axioms Ceiling.iff_le
#print axioms Ceiling.exact_word
end YNext.Book
