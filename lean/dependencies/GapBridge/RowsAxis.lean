import GapBridge.RowsGridCore
import OneYTruth.Gap.GOneGrid

/-!
# Compress exactly one ordinary coordinate together with endpoint and band

The remaining coordinates are carried unchanged. This lemma uses the
bounded one-coordinate chart from the original library.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open Function Reduct RowRec BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadBackground (base)
variable {k : ℕ} {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H k} {i j : U}
  {l u v : Num V} {x y : Axis H}
noncomputable section

def front (s : Idx H k) : GOne.Idx H :=
  ⟨s.target,s.band,fun i => if i = 0 then s.digits 0 else s.digits 1⟩

theorem front_good (h : Good n s) : GOne.Good n (front s) := h

theorem front_var {s : X → Idx H k} (h : Var H Γ s) : Var H Γ (front ∘ s) := by
  refine ⟨h.target,h.band,?_⟩
  intro i
  fin_cases i
  · exact h.digits 0
  · exact h.digits 1

def back (s : Idx H k) (i : Fin k) := s.digits i.succ.succ

theorem same_front (e : s.target = t.target)
    (a₀ : restore (s.digits 0) = restore (t.digits 0))
    (a₁ : restore (s.digits 1) = restore (t.digits 1)) : front s = front t := by
  have d₀ := congrArg (place H) a₀
  have d₁ := congrArg (place H) a₁
  rw [place_restore,place_restore] at d₀ d₁
  unfold front
  rw [e,d₀,d₁,Subsingleton.elim s.band t.band]

theorem split_lt (h : s < t) :
    front s < front t ∨ front s = front t ∧
      GridFormula.Earlier V k (pack H k (back s)) (pack H k (back t)) := by
  rcases earlier.mp h with l|⟨e,p⟩
  · exact .inl (earlier.mpr (.inl l))
  rcases Prod.Lex.lt_iff.mp p with l|⟨e',i,hv,l⟩
  · exact (l.ne (Subsingleton.elim _ _)).elim
  cases i using Fin.cases with
  | zero =>
    left
    apply earlier.mpr
    exact .inr ⟨e,Prod.Lex.lt_iff.mpr (.inr ⟨e',0,fun j lj => (Fin.not_lt_zero j lj).elim,l⟩)⟩
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      left
      refine earlier.mpr (.inr ⟨e,Prod.Lex.lt_iff.mpr (.inr ⟨e',1,?_,l⟩)⟩)
      intro j m
      have : j = 0 := by omega
      subst j
      exact hv 0 (Fin.succ_pos _)
    | succ i =>
      exact .inr ⟨same_front e (hv 0 (Fin.succ_pos _)) (hv 1
        (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _))),pack_lt
          ⟨i,fun j m => hv _ (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr m)),l⟩⟩

def word (s : Idx H k) (x : Axis H) := push H x (pack H k (back s))

theorem word_ok (s : Idx H k) (x : Axis H) :
    GridFormula.Word V (List.replicate (k+1) H.height) (word s x) :=
  word_push _ (pack_word _)

theorem place_lt (p : GOne.Place l (front s) u x) (q : GOne.Place l (front t) v y)
    (h : s < t) : number H u < number H v ∨ u = v ∧
      GridFormula.Earlier V (k+1) (word s x) (word t y) := by
  rcases split_lt h with a|⟨e,b⟩
  · exact (p.lt q a).imp id fun g => ⟨g.1,prior (.inl g.2)⟩
  have r : GOne.Place l (front s) v y := e.symm ▸ q
  obtain ⟨f,g⟩ := p.unique r
  exact .inr ⟨f,prior (.inr ⟨g,b⟩)⟩

end
#print axioms split_lt
#print axioms place_lt
end OmegaY.PTO.Gap.Thin.ParameterRows
