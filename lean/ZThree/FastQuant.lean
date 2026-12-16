import ZThree.Fast

/-! Quantification restricted to the predecessors of a varying value
or the members of a varying set. -/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Window
open OmegaY.PTO.Gap.Thin.BoundedDef (Term up)
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {τ : Input D X} {f g : X → Obj D} {P : X → Obj D → Prop}

theorem fastRegion (b : Mark U τ f) (cl : ∀ x y, P x y → before y (f x))
    (h : Fast U (up τ id) (fun w => P w.1 w.2)) :
    Fast U τ (fun x => ∃ y, P x y) := by
  refine ⟨region b.term cl h.small,?_⟩
  cases U with
  | all => trivial
  | atLimit S l =>
    intro a σ t p
    obtain ⟨c,k,m⟩ := (b.col t p).bound l
    have j : Cut S (product a c) (fun w => P (σ (read true w)) (read false w)) := by
      refine h.bound (σ:=fun w => (σ (read true w),read false w)) (in_product l t k) ?_
      rintro _ (rfl|⟨u,rfl⟩)
      · exact Col.project l false t k
      exact (p _ u.property).up l t k
    refine (Cut.project (R:=fun w v => P (σ w) v) l j).congr ?_
    intro x i
    exact exists_congr fun y => and_iff_right_of_imp fun u => m _ i _ (cl _ _ u)

def ScopeBody (U : Scope D) (τ : Input D X) (P : X → Obj D → Prop) :=
  ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
    ∀ y, Mark U υ y → Fast U υ (fun w => P (π w) (y w))

theorem exEarlier (b : Mark U τ f) (h : ScopeBody U τ P) :
    Fast U τ (fun x => ∃ y, before y (f x) ∧ P x y) :=
  fastRegion b (fun _ _ e => e.1)
    (((Mark.snd U τ).before b.fst).and (h _ (.fst τ) _ (Mark.snd U τ)))

theorem exMember (b : Mark U τ f) (h : ScopeBody U τ P) :
    Fast U τ (fun x => ∃ y, mem y (f x) ∧ P x y) :=
  fastRegion b (fun _ _ e => earlier e.1)
    (((Mark.snd U τ).mem b.fst).and (h _ (.fst τ) _ (Mark.snd U τ)))

theorem allEarlier (b : Mark U τ f) (h : ScopeBody U τ P) :
    Fast U τ (fun x => ∀ y, before y (f x) → P x y) :=
  (exEarlier (P:=fun x y => ¬P x y) b (fun _ m y t => (h _ m y t).neg)).neg.congr
    fun _ => by simp

theorem allMember (b : Mark U τ f) (h : ScopeBody U τ P) :
    Fast U τ (fun x => ∀ y, mem y (f x) → P x y) :=
  (exMember (P:=fun x y => ¬P x y) b (fun _ m y t => (h _ m y t).neg)).neg.congr
    fun _ => by simp

theorem Mark.transitive (a : Mark U τ f) : Fast U τ (fun x => Trans (f x)) := by
  refine allMember a ?_
  intro Y υ π m y t
  refine allMember t ?_
  intro Z κ ρ n z k
  exact k.mem ((m.trans n).mark a)

theorem Mark.ordinal (a : Mark U τ f) : Fast U τ (fun x => Ordinal (f x)) := by
  refine a.transitive.and (allMember a ?_)
  intro Y υ π m y t
  exact t.transitive

theorem Mark.double {w : X → Obj D} (d : Mark U τ w) (a : Mark U τ f) (b : Mark U τ g) :
    Fast U τ (fun x => w x = dbl (f x) (g x)) := by
  have p : Fast U τ (fun x => ∀ z, Obj.mem z (w x) → z=f x ∨ z=g x) := by
    refine allMember d ?_
    intro Y υ π m z t
    exact (t.eq (m.mark a)).or (t.eq (m.mark b))
  refine ((a.mem d).and ((b.mem d).and p)).congr fun x => ?_
  exact ⟨fun ⟨u,v,l⟩ => extensional fun z => Iff.trans
    ⟨l _ ,fun e => e.elim (fun h => h.symm ▸ u) (fun h => h.symm ▸ v)⟩ (mem_dbl _ _ _).symm,
    fun e => by rw [e];simp [mem_dbl]⟩

theorem Mark.pair {w : X → Obj D} (d : Mark U τ w) (a : Mark U τ f) (b : Mark U τ g) :
    Fast U τ (fun x => w x = Obj.pair (f x) (g x)) := by
  let R := fun x r s => r=dbl (f x) (f x) ∧ s=dbl (f x) (g x) ∧ w x=dbl r s
  have p : Fast U τ (fun x => ∃ r, Obj.mem r (w x) ∧ ∃ s, Obj.mem s (w x) ∧ R x r s) := by
    refine exMember d ?_
    intro Y υ π m r t
    refine exMember (m.mark d) ?_
    intro Z κ ρ n s k
    let p := m.trans n
    have a' := p.mark a
    exact ((n.mark t).double a' a').and
      ((k.double a' (p.mark b)).and ((p.mark d).double (n.mark t) k))
  refine p.congr fun x => ?_
  constructor
  · rintro ⟨r,_,s,_,rfl,rfl,h⟩
    exact h
  intro e
  rw [e]
  exact ⟨_,(mem_dbl _ _ _).mpr (.inl rfl),_,(mem_dbl _ _ _).mpr (.inr rfl),rfl,rfl,e⟩

theorem Mark.entry {w : X → Obj D} (d : Mark U τ w) (a : Mark U τ f) (b : Mark U τ g) :
    Fast U τ (fun x => Obj.mem (Obj.pair (f x) (g x)) (w x)) := by
  have p : Fast U τ (fun x => ∃ z, Obj.mem z (w x) ∧ z=Obj.pair (f x) (g x)) := by
    refine exMember d ?_
    intro Y υ π m z t
    exact t.pair (m.mark a) (m.mark b)
  exact p.congr fun _ => by simp

#print axioms Mark.entry
#print axioms Mark.ordinal
end GapStudy.ThreeSort.Local.Obj
