import ZThree.Increasing

/-! Lexicographic products of internally presented heights and
families of disjoint limit segments. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {B : Alphabet M} {D : Basis M} {S T G : Space D}
    {i j k l : M.R}

noncomputable section
namespace Height
def axis (A : Height B) : Axis M := ⟨A.has,A.lt⟩
theorem axis_def (A : Height B) : A.axis.Defined := ⟨A.has_def,A.lt_def⟩
theorem axis_good (A : Height B) : Axis.Good B A.axis :=
  ⟨fun _ a => A.supported a,A.checked.2.1,A.wf⟩

def lex (A H : Height B) :=
  let d := Axis.defined_lex B A.axis_def H.axis_def
  (Axis.lex B A.axis H.axis).height d (Axis.lex_good A.axis_good H.axis_good H.axis_def)

theorem lex_dom (A H : Height B) (x : M.R) :
    (A.lex H).has x ↔ ∃ i j, B.pair i j=x ∧ A.has i ∧ H.has j := by
  unfold lex
  exact Axis.height_has _ _ _ _

theorem lex_has (A H : Height B) (i j : M.R) :
    (A.lex H).has (B.pair i j) ↔ A.has i ∧ H.has j :=
  (A.lex_dom H _).trans (Axis.lex_has B A.axis H.axis i j)

theorem lex_lt (A H : Height B) (i j k l : M.R) :
    (A.lex H).lt (B.pair i j) (B.pair k l) ↔ A.lt i k ∨ i=k ∧ H.lt j l := by
  unfold lex
  refine Iff.trans ?_ (Axis.lex_lt B A.axis H.axis i j k l)
  exact Axis.height_lt _ _ _ _ _

end Height

namespace Space
def lex (S T : Space D) := ofHeight D (S.h.lex T.h)

theorem lex_dom (S T : Space D) (x : M.R) :
    (S.lex T).h.has x ↔ ∃ i j, D.B.pair i j=x ∧ S.h.has i ∧ T.h.has j :=
  S.h.lex_dom T.h _

theorem lex_has (S T : Space D) (i j : M.R) :
    (S.lex T).h.has (D.B.pair i j) ↔ S.h.has i ∧ T.h.has j :=
  S.h.lex_has T.h i j

theorem lex_lt (S T : Space D) (i j k l : M.R) :
    (S.lex T).h.lt (D.B.pair i j) (D.B.pair k l) ↔ S.h.lt i k ∨ i=k ∧ T.h.lt j l :=
  S.h.lex_lt T.h i j k l

theorem row_le (a : S.h.has i) (T : Space D) : T ≤ S.lex T := by
  refine Height.le_of_map D.t (fun x => D.B.pair i x)
    (fun u => (Real.const _).pair D.B.toGround (real u)) ?_ ?_
  · exact fun _ h => (lex_has _ _ _ _).mpr ⟨a,h⟩
  exact fun _ _ _ _ h => (lex_lt _ _ _ _ _ _).mpr (.inr ⟨rfl,h⟩)

theorem lex_limit (s : Limit S) (a : ∃ j, T.h.has j) : Limit (S.lex T) := by
  obtain ⟨x,u⟩ := s.1
  obtain ⟨y,v⟩ := a
  refine ⟨⟨_,(lex_has _ _ _ _).mpr ⟨u,v⟩⟩,?_⟩
  intro z k
  obtain ⟨i,j,rfl,t,w⟩ := (lex_dom _ _ _).mp k
  obtain ⟨l,h,p⟩ := s.2 _ t
  exact ⟨_,(lex_has _ _ _ _).mpr ⟨h,w⟩,(lex_lt _ _ _ _ _ _).mpr (.inl p)⟩

theorem larger_limit (S : Space D) : ∃ U, S < U ∧ Limit U :=
  ⟨_,Height.Lt.le_trans S.rises (row_le (counts_num D D.B.zero) S.next),
    lex_limit (counts_limit _) ⟨_,S.h.has_tip⟩⟩

end Space
end
#print axioms Space.larger_limit
end GapStudy.ThreeSort.Local
