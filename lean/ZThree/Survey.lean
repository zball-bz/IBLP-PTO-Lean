import ZThree.SecondPass

/-!
A survey is a partial numerical enumeration of a height. Repetitions
are allowed. Weak comparison on the numerical inputs, including its
diagonal, determines the type of the height.
-/
namespace GapStudy.ThreeSort.Local
open Function
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {B : Alphabet M} {A H : Height B}
    {R S : M.N → M.R → Prop} {x y : M.R} {i j : M.N}

def NumericGraph (M : Model) (R : M.N → M.R → Prop) :=
  ∀ {X : Type} {Γ : Ctx M X} {i x}, Term Γ.num i → Term Γ.real x →
    Simple Γ (fun w => R (i w) (x w))

structure Enumerates (M : Model) (P : M.R → Prop) (R : M.N → M.R → Prop) : Prop where
  graph : NumericGraph M R
  typed : ∀ ⦃i x⦄, R i x → P x
  covers : ∀ x, P x → ∃ i, R i x
  unique : ∀ ⦃i x y⦄, R i x → R i y → x=y

def Sized (M : Model) (P : M.R → Prop) := ∃ R, Enumerates M P R

namespace Height

def Bit (B : Alphabet M) (r : M.R) (i j : M.N) := M.lower (B.pack i j) r

structure Survey (A : Height B) (R : M.N → M.R → Prop) (r : M.R)
    : Prop extends Enumerates M A.has R where
  diag : ∀ i, Bit B r i i ↔ ∃ x, R i x
  read : ∀ ⦃i j x y⦄, R i x → R j y → (Bit B r i j ↔ A.lt x y ∨ x=y)

namespace Survey
variable {r : M.R}

theorem presence (p : Survey A R r) (q : Survey H S r) (a : R i x) : ∃ y, S i y :=
  (q.diag _).mp ((p.diag _).mpr ⟨_,a⟩)

theorem less (p : Survey A R r) (q : Survey H S r)
    {u v : M.R} (a : R i x) (b : R j y) (d : S i u) (e : S j v)
    (l : A.lt x y) : H.lt u v := by
  have s := (q.read d e).mp ((p.read a b).mpr (.inl l))
  refine s.resolve_right fun h => ?_
  rcases (p.read b a).mp ((q.read e d).mpr (.inr h.symm)) with t|t
  · exact A.asymm (p.typed a) (p.typed b) l t
  exact A.irrefl x (p.typed a) (t ▸ l)

theorem lower (p : Survey A R r) (q : Survey H S r) : Le A H := by
  let T := fun x y => ∃ i, R i x ∧ S i y
  have small : Binary (M:=M) T := by
    intro X Γ a b h k
    refine exN ?_
    intro Y Δ π m i t
    exact (p.graph t (m.real h)).and (q.graph t (m.real k))
  have t : Initial A H T := by
    refine ⟨small,?_,?_,?_⟩
    · rintro _ _ ⟨_,h,l⟩
      exact ⟨p.typed h,q.typed l⟩
    · rintro _ _ ⟨i,h,l⟩ z a t
      obtain ⟨j,u⟩ := p.covers _ a
      obtain ⟨v,w⟩ := p.presence q u
      exact ⟨v,p.less q u h w l t,j,u,w⟩
    rintro _ _ ⟨i,h,l⟩ z a t
    obtain ⟨j,u⟩ := q.covers _ a
    obtain ⟨v,w⟩ := q.presence p u
    exact ⟨v,q.less p u l w h t,j,w,u⟩
  refine ⟨_,t,?_⟩
  intro x h
  obtain ⟨i,k⟩ := p.covers _ h
  obtain ⟨y,l⟩ := p.presence q k
  exact ⟨_,i,k,l⟩

theorem same (p : Survey A R r) (q : Survey H S r) : Eqv A H :=
  ⟨p.lower q,q.lower p⟩

end Survey

def byGraph (B : Alphabet M) (F : M.F) (i : M.N) (x : M.R) := B.edge F (B.numeral i) x

theorem NumericGraph.encode (B : Alphabet M) (h : Local.NumericGraph M R) :
    ∃ F, byGraph B F = R := by
  let T := fun x y => ∃ i, B.numeral i=x ∧ R i y
  have d : Binary (M:=M) T := by
    intro X Γ x y t u
    refine exN ?_
    intro Y Δ π m i p
    exact (B.numeral_def p (m.real t)).and (h p (m.real u))
  obtain ⟨F,q⟩ := binary_family B.toGround d
  refine ⟨F,funext fun i => funext fun y => propext ((q _ _).trans ?_)⟩
  exact ⟨fun ⟨j,t,e⟩ => B.numeral_inj t ▸ e,fun e => ⟨_,rfl,e⟩⟩

end Height
#print axioms Height.Survey.same
end GapStudy.ThreeSort.Local
