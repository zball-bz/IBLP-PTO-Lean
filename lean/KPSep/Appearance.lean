import KPSep.Unbounded

namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f g h i j k l : X → U} {π : Y → X}
    {a b c d e m n o p q r s t u w x y z : U}


/-! The two marker coordinates are the first stage and the
least new input at that stage. -/

structure Test (V : Relation U) where
  seen : U → U → Prop
  check : D1 V (up {id} id) (fun z : U × U => seen z.1 z.2)

namespace Test
def Fresh (T : Test V) (a t x : U) :=
  Mem V x a ∧ Head.Ord V t ∧ T.seen x t ∧ ∀ y, Mem V y t → ¬T.seen x y

def Mark (T : Test V) (a t : U) := ∃ x, Mem V x a ∧ T.Fresh a t x

def Label (T : Test V) (a t x : U) := T.Fresh a t x ∧ ∀ y, Mem V y x → ¬T.Fresh a t y

def Event (T : Test V) (x : U) := ∃ t, Head.Ord V t ∧ T.seen x t
end Test

variable [Nonempty U] (M : KP V) (T : Test V)

omit [Nonempty U] in
theorem d1_seen (u : Term Γ f) (v : Term Γ g) :
    D1 V Γ (fun z => T.seen (f z) (g z)) := T.check.comp (add_map (one_map u) v)

include M

theorem d1_Fresh (x : Term Γ f) (y : Term Γ g) (z : Term Γ h) :
    D1 V Γ (fun u => T.Fresh (f u) (g u) (h u)) := by
  unfold Test.Fresh
  d1_form

theorem d1_Mark (x : Term Γ f) (y : Term Γ g) :
    D1 V Γ (fun u => T.Mark (f u) (g u)) := by
  unfold Test.Mark
  d1_form

theorem d1_Label (x : Term Γ f) (y : Term Γ g) (z : Term Γ h) :
    D1 V Γ (fun u => T.Label (f u) (g u) (h u)) := by
  unfold Test.Label
  d1_form

theorem Test.least (e : T.Event x) (m : Mem V x a) :
    ∃ t, T.Fresh a t x := by
  obtain ⟨t,h,k,l⟩ := M.least (d1_seen T (Term.const x) ident).1.first e
  exact ⟨t,m,h,k,l⟩

theorem Test.found (u : T.Mark a t) : ∃ x, T.Label a t x := by
  obtain ⟨x,_,v⟩ := u
  exact M.minimal (d1_Fresh M T (.const a) (.const t) ident).1.first ⟨x,v⟩

theorem Test.distinct (z : T.Fresh a s x) (w : T.Fresh a t x) : s=t := by
  rcases M.compare z.2.1 w.2.1 with p|p|p
  · exact (w.2.2.2 s p z.2.2.1).elim
  · exact p
  exact (z.2.2.2 t p w.2.2.1).elim

theorem Test.unique (o : Head.Ord V a) (e : T.Label a t x) (l : T.Label a t y) : x=y := by
  rcases M.compare (PairLex.member_ord o e.1.1) (PairLex.member_ord o l.1.1) with p|p|p
  · exact (l.2 _ p e.1).elim
  · exact p
  exact (e.2 _ p l.1).elim

#print axioms Test.unique
#print axioms d1_Label

end
end GapStudy.Separation
