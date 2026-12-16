import ZThree.Composition

/-!
High positions are limits above the first uncountable ordinal
whose stages contain all omega-sequences of their elements.
The test by a supplied enumeration has only bounded quantifiers.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c t f g z : Obj D} {X : Type} {τ : Input D X}
    {x y u v p q : X → Obj D} {K S : Space D}

def LimitOrdinal (x : Obj D) :=
  Ordinal x ∧ (∃ y, mem y x) ∧ ∀ y, mem y x → ∃ z, mem z x ∧ mem y z

def Sealed (W : Scope D) (b : Obj D) :=
  ∀ g, W.has g → MapOn (omegaObj D) b g → mem g b

def High (W : Scope D) (K : Space D) (x : Obj D) :=
  LimitOrdinal x ∧ mem (ordinal K) x ∧
    ∀ b, W.has b → PredSet x b → Sealed W b

def CheckLists (w c b t f : Obj D) :=
  ∀ v, mem v t → Fits w c b v f →
    ∃ g, mem g b ∧ MapOn w b g ∧ Factors w c b v f g

theorem limit_iff (S : Space D) : LimitOrdinal (ordinal S) ↔ Limit S := by
  refine ⟨fun m => space_limit m.2.1 m.2.2,fun l => ?_⟩
  obtain ⟨i,p⟩ := l.1
  refine ⟨ordinal_ord _,⟨_,ordinal_lt.mpr (at_lt p)⟩,?_⟩
  intro y h
  obtain ⟨j,u,rfl⟩ := (trace _ _).mp h
  obtain ⟨k,v,w⟩ := l.2 _ u
  exact ⟨_,ordinal_lt.mpr (at_lt v),ordinal_lt.mpr ((at_lt_at u v).mpr w)⟩

theorem limit_plain (a : Mark W τ x) : Plain W τ (fun w => LimitOrdinal (x w)) := by
  have h : Plain W τ (fun w => ∃ y, mem y (x w)) := by
    have e := Plain.some (R:=fun _ y => y=y) false a
      (Plain.eq (Mark.snd _ _) (Mark.snd _ _))
    exact e.congr fun _ => by simp [Part]
  refine (Plain.ordinal a).and (h.and (Plain.forallPart false a ?_))
  intro Y υ π m y t
  refine Plain.existsPart false (m.pull a) ?_
  intro Z κ ρ n z k
  exact Plain.mem (n.pull t) k

theorem check_lists (s : Mark W τ x) (a : Mark W τ y) (b : Mark W τ u)
    (l : Mark W τ p) (h : Mark W τ q) :
    Plain W τ (fun w => CheckLists (x w) (y w) (u w) (p w) (q w)) := by
  refine Plain.forallPart false l ?_
  intro Y υ π m v t
  refine (fits_plain (m.pull s) (m.pull a) (m.pull b) t (m.pull h)).imp
    (Plain.existsPart false (m.pull b) ?_)
  intro Z κ ρ n g k
  let e := m.trans n
  exact (map_plain (e.pull s) (e.pull b) k).and
    (factors_plain (e.pull s) (e.pull a) (e.pull b) (n.pull t) (e.pull h) k)

theorem check_iff (n : Numerical W) (l : W.has c) (u : W.has b)
    (h : Functions W (omegaObj D) c t) (w : W.has f) (e : Onto c b f) :
    CheckLists (omegaObj D) c b t f ↔ Sealed W b := by
  constructor
  · intro d g m p
    obtain ⟨v,a,s,q⟩ := p.lift e m w n.omega u l
    have r : Factors (omegaObj D) c b v f g := fun _ _ _ _ _ _ => q _ _ _
    obtain ⟨z,k,b,y⟩ := d _ ((h.2 _).mpr ⟨a,s⟩) (r.fits s p)
    exact y.unique r s e b p ▸ k
  intro d v m p
  obtain ⟨a,s⟩ := (h.2 _).mp m
  obtain ⟨g,k,q,y⟩ := p.compose s n.omega u l a w
  exact ⟨g,d _ k q,q,y⟩

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K S : Space D}

theorem high_iff (h : W.has (ordinal S)) :
    High W K (ordinal S) ↔ Limit S ∧ K < S ∧ Sealed W (level S) := by
  unfold High
  rw [limit_iff,ordinal_lt]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · exact fun p => p _ (Scope.lower_level h) (level_order S)
  intro p b _ q
  exact (q.unique (level_order S)).symm ▸ p

#print axioms high_iff
#print axioms check_iff
end GapStudy.ThreeSort.Local.Obj
