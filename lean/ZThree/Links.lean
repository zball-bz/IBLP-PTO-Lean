import ZThree.FastQuant

/-! Binary relations on bounded domains and their actual graphs.
Partial surjections are permitted to be undefined on any number
of arguments. Extra graph entries outside both bounds are ignored.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {U : Scope D}
    {X : Type} {τ : Input D X} {f g h : X → Obj D} {a b c x y z : Obj D}
    {R : Obj D → Obj D → Prop}

theorem before_pair (x y : Obj D) : before x (pair x y) ∧ before y (pair x y) := by
  have e := earlier ((mem_dbl _ (dbl x x) (dbl x y)).mpr (.inr rfl))
  exact ⟨trans (earlier ((mem_dbl x x y).mpr (.inl rfl))) e,
    trans (earlier ((mem_dbl y x y).mpr (.inr rfl))) e⟩

def Link (U : Scope D) (R : Obj D → Obj D → Prop) :=
  ∀ {X : Type} {τ : Input D X} {f g}, Mark U τ f → Mark U τ g →
    Fast U τ (fun w => R (f w) (g w))

def Predicate (U : Scope D) (P : Obj D → Prop) :=
  ∀ {X : Type} {τ : Input D X} {f}, Mark U τ f → Fast U τ (fun w => P (f w))

theorem Predicate.sep {P : Obj D → Prop} (d : Predicate U P) (h : U.has a) :
    Slice U a P := (d (Mark.id _)).sep h

theorem Link.slice (d : Link U R) (h : U.has a) (k : U.has b) :
    ∃ r, U.has r ∧ ∀ w, mem w r ↔ ∃ x, mem x a ∧ ∃ y, mem y b ∧ w=pair x y ∧ R x y := by
  let P := fun z => ∃ x, mem x a ∧ ∃ y, mem y b ∧ z=pair x y ∧ R x y
  have p : Predicate U P := by
    intro X τ z t
    refine exMember (Mark.const h) ?_
    intro Y υ π m x v
    refine exMember (Mark.const k) ?_
    intro Z κ ρ n y w
    exact (((m.trans n).mark t).pair (n.mark v) w).and (d (n.mark v) w)
  obtain ⟨r,q,e⟩ := p.sep (Scope.product h k)
  refine ⟨r,q,fun z => (e _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,l,y,m,u,_⟩
  exact (mem_product _ _ _).mpr ⟨_,_,l,m,u⟩

def Table (a b : Obj D) (R : Obj D → Obj D → Prop) (g : Obj D) :=
  ∀ x y, mem (pair x y) g ↔ mem x a ∧ mem y b ∧ R x y

theorem Link.table (d : Link U R) (h : U.has a) (k : U.has b) :
    ∃ r, U.has r ∧ Table a b R r := by
  obtain ⟨r,t,e⟩ := d.slice h k
  refine ⟨r,t,fun x y => (e _).trans ⟨?_,fun ⟨l,m,p⟩ => ⟨_,l,_,m,rfl,p⟩⟩⟩
  rintro ⟨i,l,j,m,u,p⟩
  obtain ⟨rfl,rfl⟩ := pair_injective u
  exact ⟨l,m,p⟩

def Onto (a b g : Obj D) :=
  (∀ y, mem y b → ∃ x, mem x a ∧ mem (pair x y) g) ∧
  ∀ x, mem x a → ∀ y, mem y b → ∀ z, mem z b →
    mem (pair x y) g → mem (pair x z) g → y=z

def Covers (U : Scope D) (a b : Obj D) := ∃ g, U.has g ∧ Onto a b g

theorem Mark.onto (s : Mark U τ f) (b : Mark U τ g) (t : Mark U τ h) :
    Fast U τ (fun w => Onto (f w) (g w) (h w)) := by
  refine Fast.and (allMember b ?_) (allMember s ?_)
  · intro Y υ π m y v
    refine exMember (m.mark s) ?_
    intro Z κ ρ n x k
    exact ((m.trans n).mark t).entry k (n.mark v)
  intro Y υ π m x k
  refine allMember (m.mark b) ?_
  intro Z κ ρ n y l
  refine allMember ((m.trans n).mark b) ?_
  intro W ξ σ p z v
  have t' := ((m.trans n).trans p).mark t
  have x' := (n.trans p).mark k
  exact (t'.entry x' (p.mark l)).imp ((t'.entry x' v).imp ((p.mark l).eq v))

theorem Link.covers (d : Link U R) (h : U.has a) (k : U.has b)
    (surj : ∀ y, mem y b → ∃ x, mem x a ∧ R x y)
    (single : ∀ x, mem x a → ∀ y, mem y b → ∀ z, mem z b → R x y → R x z → y=z) :
    Covers U a b := by
  obtain ⟨r,p,w⟩ := d.table h k
  refine ⟨r,p,?_,fun x a y b z c e f => single x a y b z c
    ((w x y).mp e).2.2 ((w x z).mp f).2.2⟩
  intro y m
  obtain ⟨x,l,t⟩ := surj _ m
  exact ⟨_,l,(w _ _).mpr ⟨l,m,t⟩⟩

theorem Covers.sub (p : Covers U a b) (e : ∀ x, mem x c → mem x b) : Covers U a c := by
  obtain ⟨g,h,k,s⟩ := p
  exact ⟨g,h,fun x m => k _ (e _ m),fun x l y m z n => s x l y (e _ m) z (e _ n)⟩

theorem Covers.refl (p : U.has a) : Covers U a a :=
  Link.covers (R:=Eq) (fun h k => h.eq k) p p
    (fun _ t => ⟨_,t,rfl⟩) (fun _ _ _ _ _ _ e f => e.symm.trans f)

theorem Covers.trans (p : Covers U a b) (q : Covers U b c)
    (u : U.has a) (v : U.has b) (w : U.has c) : Covers U a c := by
  obtain ⟨r,t,h,g⟩ := p
  obtain ⟨s,k,l,m⟩ := q
  let R := fun x z => ∃ y, mem y b ∧ mem (pair x y) r ∧ mem (pair y z) s
  have d : Link U R := by
    intro X τ x z f e
    refine exMember (Mark.const v) ?_
    intro Y υ π n y j
    exact ((Mark.const t).entry (n.mark f) j).and ((Mark.const k).entry j (n.mark e))
  refine d.covers u w ?_ ?_
  · intro z a
    obtain ⟨y,b,f⟩ := l _ a
    obtain ⟨x,c,e⟩ := h _ b
    exact ⟨_,c,y,b,e,f⟩
  rintro x a y b z c ⟨i,hi,r₁,s₁⟩ ⟨j,hj,r₂,s₂⟩
  obtain rfl := g x a i hi j hj r₁ r₂
  exact m i hi y b z c s₁ s₂

#print axioms Link.covers
#print axioms Covers.trans
end GapStudy.ThreeSort.Local.Obj
