import ZThree.SurveyTest

/-! If a class of real codes has an external internal enumeration,
then some height has no weak-order code in that class. The proof
uses equality of the represented order types, not a choice of
canonical real presentations. -/
namespace GapStudy.ThreeSort.Local.Height
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {P : M.R → Prop} {E : M.N → M.R → Prop}

def record (B : Alphabet M) (E : M.N → M.R → Prop) (x : M.R) (d e : M.F) :=
  ∃ a : Eligible B d e, ∃ i, B.numeral i=x ∧ ∃ y, E i y ∧
    ∃ F, Survey (⟨d,e,a⟩ : Height B) (byGraph B F) y

theorem record_names (B : Alphabet M) (p : Enumerates M P E) :
    Names B 0 (record B E) := by
  constructor
  · intro X Γ x d e h u v
    refine dguard ((eligible_def B u v).toDef _ _) ?_
    intro Y Δ π m a
    let H := fun w => (⟨_,_,a w⟩ : Height B)
    have k : Visible Δ H := ⟨m.fam u,m.fam v⟩
    refine sigN B.low.singles ?_
    intro Z Θ ρ n i t
    refine ((B.numeral_def t ((m.trans n).real h)).toDef _ _).and (sigR B.low.singles ?_)
    intro L Λ σ l y q
    refine ((p.graph (l.num t) q).toDef _ _).and (exF ?_)
    intro W Φ τ s F r
    exact (survey_def (k.comp ((n.trans l).trans s)) r (s.real q)).toDef _ _
  · exact fun ⟨a,_⟩ => a
  · rintro _ _ _ ⟨_,i,rfl,_⟩
    exact B.c_num _
  rintro _ H K ⟨_,i,rfl,y,h,F,l⟩ ⟨_,j,e,z,q,G,w⟩
  obtain rfl := B.numeral_inj e
  obtain rfl := p.unique h q
  exact Survey.same (A:=H) (H:=K) l w

theorem exclude (B : Alphabet M) (t : LevelCA M 1) (p : Sized M P) :
    ∃ H : Height B, ∀ x, P x → ∀ R, ¬Survey H R x := by
  obtain ⟨E,p⟩ := p
  obtain ⟨H,k⟩ := (record_names B p).missing_type t
  refine ⟨H,?_⟩
  intro x h R e
  obtain ⟨i,m⟩ := p.covers _ h
  obtain ⟨F,w⟩ := NumericGraph.encode B e.graph
  have u : Survey H (byGraph B F) x := by rw [w];exact e
  exact k ⟨_,H,⟨H.checked,i,rfl,x,m,F,u⟩,Eqv.refl _⟩

#print axioms exclude
end GapStudy.ThreeSort.Local.Height
