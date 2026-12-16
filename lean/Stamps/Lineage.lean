import Tickets.Bound

/-! Markers refer to earlier positions on a chosen path. Boolean false
means an earlier segment, true an earlier position of this segment.
A movement acts on all earlier markers, including those inside names. -/
namespace GapStudy.Refutation
structure Lineage where
  A : Type
  prior : Bool → A → A → Prop
  previous {a b c : A} : prior true b c → prior false a c → prior false a b
  split {a b : A} : prior false a b → ¬prior true a b
  trans {i j : Bool} {a b c : A} : prior i a b → prior j b c → prior (i && j) a c

namespace Lineage
variable {T : Lineage} {a b c z : T.A} {i j : Bool}

abbrev Old (T : Lineage) := T.prior false
abbrev Here (T : Lineage) := T.prior true
def Prev (T : Lineage) (a b : T.A) := ∃ i, T.prior i a b

theorem ahead (h : T.prior i a b) : T.Prev a b := ⟨i,h⟩
theorem Prev.trans (h : T.Prev a b) (k : T.Prev b c) : T.Prev a c := by
  obtain ⟨i,u⟩ := h
  obtain ⟨j,v⟩ := k
  exact ahead (T.trans u v)

theorem below_old (h : T.prior i a b) (k : T.Old b c) : T.Old a c := by
  cases i <;> exact T.trans h k

theorem old_below (h : T.Old a b) (k : T.prior i b c) : T.Old a c := T.trans h k

theorem below_here (h : T.prior i a b) (k : T.Here b c) : T.prior i a c := by
  cases i <;> exact T.trans h k

/-- No injectivity condition is needed on unreferenced positions. -/
structure Change (T : Lineage) (a b : T.A) where
  act : T.A → T.A
  prior ⦃i : Bool⦄ ⦃x : T.A⦄ : T.prior i x a → T.prior i (act x) b
  inside ⦃y : T.A⦄ : T.Prev y a → ∀ ⦃i x⦄, T.prior i x y → T.prior i (act x) (act y)

namespace Change
variable (f : T.Change a b)

theorem prev (e : T.Prev z a) : T.Prev (f.act z) b := by
  obtain ⟨i,l⟩ := e
  exact ahead (f.prior l)

def ident (a : T.A) : T.Change a a where
  act := id
  prior := fun _ _ h => h
  inside := fun _ _ _ _ h => h

def thenDo (g : T.Change b c) : T.Change a c where
  act := g.act ∘ f.act
  prior := fun _ _ h => g.prior (f.prior h)
  inside := fun _ e _ _ h => g.inside (f.prev e) (f.inside e h)

def sub (e : T.Prev z a) : T.Change z (f.act z) where
  act := f.act
  prior := f.inside e
  inside := fun _ h => f.inside (h.trans e)

theorem ext {g : T.Change a b} (h : f.act=g.act) : f = g := by cases f;cases g;congr

def agrees (g : T.Change a b) : Prop := ∀ x, T.Prev x a → f.act x = g.act x

theorem agree_comp {g : T.Change a b} (e : f.agrees g) (h : T.Change b c) :
    (f.thenDo h).agrees (g.thenDo h) := fun x a => congrArg _ (e x a)

theorem comp_agree {g h : T.Change b c} (e : g.agrees h) :
    (f.thenDo g).agrees (f.thenDo h) := fun _ d => e _ (f.prev d)

end Change
end Lineage
end GapStudy.Refutation
