import ZThree.OrderedProduct

/-!
A strictly increasing supply of limit sections over any prescribed
height. All of their upper cuts are marked in one ambient space.
-/
namespace GapStudy.ThreeSort.Local.Space
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} {A G : Space D} {i j : M.R}
noncomputable section

def post (B : Alphabet M) (i : M.R) := B.pair i (Height.tip B)

def window (A G : Space D) (i : M.R) :=
  (A.lex G.next).atPoint (post D.B i)

theorem post_def (B : Alphabet M) {X : Type} {Γ : Ctx M X} {f : X → M.R}
    (a : Term Γ.real f) : Real Γ (fun x => post B (f x)) :=
  (real a).pair B.toGround (Real.const _)

theorem post_has (G : Space D) (a : A.h.has i) :
    (A.lex G.next).h.has (post D.B i) := (lex_has _ _ _ _).mpr ⟨a,G.h.has_tip⟩

theorem window_mono (G : Space D) (a : A.h.has i) (b : A.h.has j) (l : A.h.lt i j) :
    A.window G i < A.window G j :=
  (at_lt_at (post_has G a) (post_has G b)).mpr ((lex_lt _ _ _ _ _ _).mpr (.inl l))

theorem inside_row (a : A.h.has i) (b : G.h.has j) :
    (A.window G i).h.has (D.B.pair i (Height.lift D.B j)) := by
  refine ((A.lex G.next).h.cut_domain _ _).mpr ⟨?_,?_⟩
  · exact (lex_has _ _ _ _).mpr ⟨a,(G.h.succ_has _).mpr (.inr ⟨_,b,rfl⟩)⟩
  exact (lex_lt _ _ _ _ _ _).mpr (.inr ⟨rfl,(G.h.old_below_tip _).mpr ⟨_,b,rfl⟩⟩)

theorem window_large (G : Space D) (a : A.h.has i) : G ≤ A.window G i := by
  refine Height.le_of_map D.t (fun z => D.B.pair i (Height.lift D.B z)) ?_
    (fun _ h => inside_row a h) ?_
  · intro X Γ x t
    exact (Real.const _).pair D.B.toGround ((Real.const _).pair D.B.toGround (real t))
  intro x y p q h
  exact ((A.lex G.next).h.cut_order _ _ _).mpr ((lex_lt _ _ _ _ _ _).mpr
    (.inr ⟨rfl,(G.h.succ_order _ _).mpr ((Height.lift_lt p q).mpr h)⟩))

theorem window_limit (l : Limit G) (a : A.h.has i) : Limit (A.window G i) := by
  obtain ⟨x,h⟩ := l.1
  refine ⟨⟨_,inside_row a h⟩,?_⟩
  intro z p
  obtain ⟨s,t⟩ := ((A.lex G.next).h.cut_domain _ _).mp p
  obtain ⟨j,u,rfl,d,f⟩ := (lex_dom _ _ _).mp s
  rcases (lex_lt _ _ _ _ _ _).mp t with b|⟨rfl,b⟩
  · exact ⟨_,inside_row a h,((A.lex G.next).h.cut_order _ _ _).mpr
      ((lex_lt _ _ _ _ _ _).mpr (.inl b))⟩
  obtain ⟨v,w,rfl⟩ := (G.h.old_below_tip _).mp b
  obtain ⟨y,q,r⟩ := l.2 _ w
  exact ⟨_,inside_row a q,((A.lex G.next).h.cut_order _ _ _).mpr
    ((lex_lt _ _ _ _ _ _).mpr (.inr ⟨rfl,(G.h.succ_order _ _).mpr
      ((Height.lift_lt w q).mpr r)⟩))⟩

end
#print axioms window_limit
#print axioms window_large
end GapStudy.ThreeSort.Local.Space
