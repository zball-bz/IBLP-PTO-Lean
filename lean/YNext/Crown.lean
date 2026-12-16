import YNext.ReadLane

/-! Close a cofinal sequence by adding its prescribed limit word and
physical endpoint. A separate equality case is essential at that endpoint. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


structure Crown extends Lane where
  word : GeneratedExpr
  diagram : Diagram
  valid_top : Path D diagram
  source_iff : ∀ s, toLane.source s ↔ rho s<rho word
  target_iff : ∀ X, toLane.target X ↔ Shift.R X<Shift.R diagram

namespace Crown
variable (c : Crown)

theorem open_source (u : rho s≤rho c.word) (e : s.val.values≠c.word.val.values) :
    c.source s := (c.source_iff _).mpr (u.lt_of_ne (fun h => e (by rw [rho_inj h])))

def put (s : GeneratedExpr) (u : rho s≤rho c.word) : Diagram :=
  if e : s.val.values=c.word.val.values then c.diagram else c.write s (c.open_source u e)

theorem put_top : c.put c.word le_rfl=c.diagram := dif_pos rfl

theorem put_old (a : c.source s) (u : rho s≤rho c.word) : c.put s u=c.write s a :=
  dif_neg (fun e => ((c.source_iff _).mp a).ne (congrArg rho (values_ext e)))

theorem within_target (a : c.source s) : Shift.R (c.write s a)<Shift.R c.diagram :=
  (c.target_iff _).mp ⟨_,c.high a⟩

theorem put_ok (s : GeneratedExpr) (u : rho s≤rho c.word) : Path D (c.put s u) := by
  unfold put;split
  · exact c.valid_top
  exact c.valid _ _

theorem strict_put (a : rho s≤rho c.word) (b : rho t≤rho c.word) (l : rho s<rho t) :
    Shift.R (c.put s a)<Shift.R (c.put t b) := by
  have u := (c.source_iff s).mpr (l.trans_le b)
  rw [c.put_old u]
  rcases b.eq_or_lt with q|q
  · have := rho_inj q;subst t;rw [c.put_top];exact c.within_target _
  rw [c.put_old ((c.source_iff _).mpr q)]
  exact c.strict _ _ l

def page : Page where
  top := c.word
  write := c.put
  valid := c.put_ok
  strict := c.strict_put
  read X v b := by
    rw [c.put_top] at b
    if e : X=c.diagram then
      refine ⟨c.word,le_rfl,?_⟩
      intro t l
      rcases l.eq_or_lt with u|u
      · have := rho_inj u;subst t;rw [c.put_top,e];exact iff_of_true le_rfl le_rfl
      have w := c.strict_put l le_rfl u
      rw [c.put_top,←e] at w
      exact iff_of_false u.not_ge w.not_ge
    else
      have q := (c.target_iff X).mpr (b.lt_of_ne (fun h => e (YCompare.Flat.same v c.valid_top h)))
      have z := (c.source_iff _).mp (c.read_ok v q)
      refine ⟨c.read X v q,z.le,?_⟩
      intro t l
      rcases l.eq_or_lt with u|u
      · have := rho_inj u;subst t;rw [c.put_top];exact iff_of_true z.le b
      rw [c.put_old ((c.source_iff _).mpr u)]
      exact c.adj _ _ _

theorem end_page : c.page.endAt=c.diagram := c.put_top

end Crown
#print axioms Crown.page
end YNext.Book
