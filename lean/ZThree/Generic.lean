import ZThree.ExternallySmall

/-! A countable list of external requirements can be imposed in
addition to deciding every ground subset of the forcing. This
uses a chain indexed by the external natural numbers only. Every
member of the chain is a real condition of the given scope. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P p q a : Obj D} {I : Type}

def ChoosesSet (P a p : Obj D) :=
  mem p a ∨ Deny P (fun q => mem q a) p

def Everywhere (P : Obj D) (T : Obj D → Prop) :=
  ∀ p, mem p P → ∃ q, Stronger P p q ∧ T q

omit [OrderedBasis D] in
theorem settles_dense (P a : Obj D) : Everywhere P (ChoosesSet P a) := by
  intro p h
  by_cases v : Deny P (fun q => mem q a) p
  · exact ⟨p,.refl h,.inr v⟩
  obtain ⟨q,k,l,m⟩ := not_not.mp v
  exact ⟨q,⟨k,l⟩,.inl m⟩

structure Generic (W : Scope D) (K : Space D) (P : Obj D) where
  force : Forcing W K P
  has : Obj D → Prop
  legal : ∀ ⦃p⦄, has p → mem p P
  up : ∀ ⦃p q⦄, mem p P → Sub p q → has q → has p
  both : ∀ ⦃p q⦄, has p → has q → ∃ r, has r ∧ Sub p r ∧ Sub q r
  meets : ∀ a, W.has a → ∃ p, has p ∧ ChoosesSet P a p

namespace Generic
variable (v : Generic W K P)
include v

theorem nonempty : ∃ p, v.has p := by
  obtain ⟨p,h,_⟩ := v.meets _ v.force.has
  exact ⟨p,h⟩

theorem held {F : Obj D → Prop} (e : ∀ t, mem t P → (mem t a ↔ F t))
    (m : W.has a) : ∃ p, v.has p ∧ (F p ∨ Deny P F p) := by
  obtain ⟨p,k,(h|h)⟩ := v.meets _ m
  · exact ⟨_,k,.inl ((e _ (v.legal k)).mp h)⟩
  exact ⟨_,k,.inr fun ⟨q,d,l,r⟩ => h ⟨_,d,l,(e _ d).mpr r⟩⟩

theorem accepts {F : Obj D → Prop} (m : W.has a)
    (e : ∀ t, mem t P → (mem t a ↔ F t)) (k : v.has p)
    (t : ∀ q, Stronger P p q → ∃ r, Stronger P q r ∧ F r) :
    ∃ r, v.has r ∧ F r := by
  obtain ⟨q,l,(h|h)⟩ := v.held e m
  · exact ⟨_,l,h⟩
  obtain ⟨r,b,u,w⟩ := v.both k l
  obtain ⟨z,f,g⟩ := t _ ⟨v.legal b,u⟩
  exact (h ⟨_,f.1,w.trans f.2,g⟩).elim

theorem extend (h : v.has p) (u : v.has q) :
    ∃ r, v.has r ∧ Stronger P p r ∧ Stronger P q r := by
  obtain ⟨r,j,k,l⟩ := v.both h u
  exact ⟨r,j,⟨v.legal j,k⟩,v.legal j,l⟩

end Generic

theorem generic_with [_root_.Countable M.F] [_root_.Countable M.R] [_root_.Countable I]
    (d : Forcing W K P) (a : mem p P) (H : I → Obj D → Prop)
    (h : ∀ i, Everywhere P (H i)) :
    ∃ v : Generic W K P, v.has p ∧ ∀ i, ∃ q, v.has q ∧ H i q := by
  let J := Obj D ⊕ I
  haveI : Nonempty J := ⟨.inl p⟩
  obtain ⟨f,s⟩ := exists_surjective_nat J
  let Q : J → Obj D → Prop := Sum.elim (ChoosesSet P) H
  have t : ∀ j, Everywhere P (Q j) := by
    rintro (u|i)
    · exact settles_dense _ _
    exact h _
  let A := {x // mem x P}
  have next : ∀ n (x : A), ∃ y : A, Sub x.val y.val ∧ Q (f n) y.val := by
    intro n x
    obtain ⟨y,k,m⟩ := t (f n) _ x.property
    exact ⟨⟨y,k.1⟩,k.2,m⟩
  choose g e using next
  let seq := Nat.rec (motive:=fun _ => A) ⟨p,a⟩ g
  have step (n) : Sub (seq n).val (seq (n+1)).val ∧ Q (f n) (seq (n+1)).val :=
    e n (seq n)
  have mono {n k} (z : n≤k) : Sub (seq n).val (seq k).val := by
    induction z with
    | refl => exact .refl _
    | step _ ih => exact ih.trans (step _).1
  let L := fun x => mem x P ∧ ∃ n, Sub x (seq n).val
  have l (n) : L (seq n).val := ⟨(seq n).property,n,.refl _⟩
  have hit (j) : ∃ q, L q ∧ Q j q := by
    obtain ⟨n,rfl⟩ := s j
    exact ⟨_,l (n+1),(step n).2⟩
  have b : ∀ ⦃x y⦄, L x → L y → ∃ r, L r ∧ Sub x r ∧ Sub y r := by
    rintro x y ⟨_,n,u⟩ ⟨_,k,v⟩
    exact ⟨_,l (max n k),u.trans (mono (le_max_left _ _)),v.trans (mono (le_max_right _ _))⟩
  exact ⟨⟨d,L,fun _ h => h.1,fun _ _ m u ⟨_,n,v⟩ => ⟨m,n,u.trans v⟩,
    b,fun x _ => hit (.inl x)⟩,l 0,fun i => hit (.inr i)⟩

#print axioms generic_with
end GapStudy.ThreeSort.Local.Obj
