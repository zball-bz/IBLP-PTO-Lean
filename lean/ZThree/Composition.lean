import ZThree.Lookup

/-!
Composition through a partial enumeration, including a test for
whether a given sequence stays on its domain. The comparison uses
only the three displayed sets and three function graphs.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a b c t f g h : Obj D} {X : Type} {τ : Input D X}
    {s u v p q r : X → Obj D}

def Fits (a c b t f : Obj D) :=
  ∀ i, mem i a → ∃ x, mem x c ∧ At t i x ∧ ∃ y, mem y b ∧ At f x y

def Factors (a c b t f g : Obj D) :=
  ∀ i, mem i a → ∀ x, mem x c → ∀ y, mem y b →
    At t i x → At g i y → At f x y

theorem fits_plain (d : Mark W τ s) (e : Mark W τ u) (l : Mark W τ v)
    (m : Mark W τ p) (k : Mark W τ q) :
    Plain W τ (fun z => Fits (s z) (u z) (v z) (p z) (q z)) := by
  refine Plain.forallPart false d ?_
  intro Y υ π n i a
  refine Plain.existsPart false (n.pull e) ?_
  intro Z κ ρ h x b
  let g := n.trans h
  refine (Plain.entry (g.pull m) (h.pull a) b).and (Plain.existsPart false (g.pull l) ?_)
  intro I ξ σ w y c
  exact Plain.entry ((g.trans w).pull k) (w.pull b) c

theorem factors_plain (d : Mark W τ s) (e : Mark W τ u) (l : Mark W τ v)
    (m : Mark W τ p) (k : Mark W τ q) (t : Mark W τ r) :
    Plain W τ (fun z => Factors (s z) (u z) (v z) (p z) (q z) (r z)) := by
  refine Plain.forallPart false d ?_
  intro Y υ π n i a
  refine Plain.forallPart false (n.pull e) ?_
  intro Z κ ρ h x b
  refine Plain.forallPart false ((n.trans h).pull l) ?_
  intro I ξ σ w y c
  let g := (n.trans h).trans w
  have i' := (h.trans w).pull a
  have x' := w.pull b
  exact (Plain.entry (g.pull m) i' x').imp
    ((Plain.entry (g.pull t) i' c).imp (Plain.entry (g.pull k) x' c))

theorem Factors.fits (d : Factors a c b t f g) (u : MapOn a c t) (v : MapOn a b g) :
    Fits a c b t f := by
  intro i m
  obtain ⟨x,l,p⟩ := u.value m
  obtain ⟨y,q,h⟩ := v.value m
  exact ⟨x,l,p,y,q,d _ m _ l _ q p h⟩

theorem map_ext (d : MapOn a b g) (e : MapOn a b h)
    (p : ∀ i x y, At g i x → At h i y → x=y) : g=h := by
  refine extensional fun z => ⟨fun m => ?_,fun m => ?_⟩
  · obtain ⟨i,a,x,_,rfl⟩ := d.1 _ m
    obtain ⟨y,_,q⟩ := e.value a
    exact (p i x y m q).symm ▸ q
  obtain ⟨i,a,y,_,rfl⟩ := e.1 _ m
  obtain ⟨x,_,q⟩ := d.value a
  exact p i x y q m ▸ q

theorem Factors.unique (p : Factors a c b t f g) (q : Factors a c b t f h)
    (s : MapOn a c t) (e : Onto c b f) (u : MapOn a b g) (v : MapOn a b h) : g=h := by
  refine map_ext u v ?_
  intro i x y d r
  obtain ⟨a,m⟩ := u.1.read d
  have n := (v.1.read r).2
  obtain ⟨z,l,w⟩ := s.value a
  exact e.2 _ l _ m _ n (p _ a _ l _ m w d) (q _ a _ l _ n w r)

theorem Fits.compose (d : Fits a c b t f) (s : MapOn a c t)
    (aa : W.has a) (ab : W.has b) (ac : W.has c) (at' : W.has t) (af : W.has f) :
    ∃ g, W.has g ∧ MapOn a b g ∧ Factors a c b t f g := by
  let R := fun i y => ∃ x, mem x c ∧ At t i x ∧ At f x y
  have p : Link W R := by
    intro X τ i y l q
    refine exMember (Mark.const ac) ?_
    intro Y υ π n x k
    exact ((Mark.const at').entry (n.mark l) k).and ((Mark.const af).entry k (n.mark q))
  have u (i) (m : mem i a) : ∃ y, mem y b ∧ R i y := by
    obtain ⟨x,l,v,y,k,w⟩ := d i m
    exact ⟨y,k,x,l,v,w⟩
  obtain ⟨g,l,v,w⟩ := least_values p aa ab u
  refine ⟨g,l,v,?_⟩
  intro i _ x _ y _ e h
  obtain ⟨z,_,k,q⟩ := w _ _ h
  exact s.unique k e ▸ q

theorem Factors.closed (p : Factors a c b t f g)
    (s : MapOn a c t) (e : Onto c b f) (u : MapOn a b g)
    (aa : W.has a) (ab : W.has b) (ac : W.has c) (at' : W.has t) (af : W.has f) :
    W.has g := by
  obtain ⟨h,t,v,q⟩ := (p.fits s u).compose s aa ab ac at' af
  exact q.unique p s e v u ▸ t

#print axioms Factors.closed
end GapStudy.ThreeSort.Local.Obj
