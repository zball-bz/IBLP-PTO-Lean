import Stamps.Atlas

/-! Real names live in a strictly earlier segment. A family or
a gate mark lives earlier in the current segment. -/
namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort
variable {C : Scale} {T : Lineage} {m : ℕ} (D : Atlas C T m)
  {u v w : C.G.W} {k : ℕ} {p : Body}

abbrev space (i : Bool) : Fibre C.G where
  D w := T.Name i (D.key w)
  map f := (D.send f).name
  one := fun x => ((D.send _).name_eq (D.unit _) x).trans (Change.name_id x)
  two := fun f g x => ((D.send _).name_eq (D.comp f g) x).trans (Change.name_comp _ _ _)

abbrev table : Fibre C.G where
  D w := T.Mask (D.key w)
  map f := (D.send f).mask
  one := fun x => ((D.send _).mask_eq (D.unit _) x).trans (Change.mask_id x)
  two := fun f g x => ((D.send _).mask_eq (D.comp f g) x).trans (Change.mask_comp _ _ _)

abbrev stock : Supplies C where
  R := D.space false
  F := D.space true
  M := D.table
  real _ := ⟨nil _ _⟩
  fam _ := ⟨nil _ _⟩

def useN (k : ℕ) (p : Body) (X : T.Real (D.key w)) (a : T.Env (D.key w)) :=
  ∃ z, ∃ e : T.Old z (D.key w), ∃ d, X = named e k p d ∧
  ∃ f : T.Change z (D.key w), D.arc m f ∧ ∃ n, a = (f.env d).number n

def useR (k : ℕ) (p : Body) (Y : T.Fam (D.key w)) (a : T.Env (D.key w)) :=
  ∃ z, ∃ e : T.Here z (D.key w), ∃ d, Y = named e k p d ∧
  ∃ f : T.Change z (D.key w), D.arc m f ∧ ∃ x, a = (f.env d).real x

abbrev rights : Rights D.stock where
  ok d _ t a := Mask.OK d t a
  nums k p _ := D.useN k p
  sets k p _ := D.useR k p

variable {D} (h : D.Operations)
include h

theorem Operations.sendN (g : C.G.Hom w v) {X a} (b : D.useN (w:=w) k p X a) :
    D.useN (w:=v) k p ((D.send g).name X) ((D.send g).env a) := by
  obtain ⟨z,e,d,rfl,f,t,n,rfl⟩ := b
  obtain ⟨l,u,j⟩ := h.auth g (ahead e) f t
  refine ⟨_,_,_,Change.named _ _ _ _ _,l,u,n,?_⟩
  rw [Change.number,← Change.env_comp,← Change.env_comp,Change.env_eq _ j]

theorem Operations.sendR (g : C.G.Hom w v) {Y a} (b : D.useR (w:=w) k p Y a) :
    D.useR (w:=v) k p ((D.send g).name Y) ((D.send g).env a) := by
  obtain ⟨z,e,d,rfl,f,t,x,rfl⟩ := b
  obtain ⟨l,u,j⟩ := h.auth g (ahead e) f t
  refine ⟨_,_,_,Change.named _ _ _ _ _,l,u,(D.send g).name x,?_⟩
  rw [Change.real,← Change.env_comp,← Change.env_comp,Change.env_eq _ j]

theorem Operations.permit (g : C.G.Hom w v) {q : D.stock.Request w}
    (e : D.rights.allowed m q) : D.rights.allowed m (q.map g) := by
  cases q with
  | nums => exact ⟨e.1,h.sendN _ e.2⟩
  | sets => exact ⟨e.1,h.sendR _ e.2⟩
  | gate => exact ⟨e.1,Mask.OK.move e.2 (D.send g)⟩
  | command => exact e

theorem Operations.hop : ∀ s, ∃ d, ∀ w, d ≤ C.pay w →
    ∃ v, ∃ _f : C.G.Hom w v, s ≤ C.pay v ∧ ∃ u, ∃ g : C.G.Hom v u,
      s ≤ C.pay u ∧ D.stored v u ∧ ∃ e : T.Here (D.key v) (D.key u),
      D.arc m (D.send g) ∧ (D.send g).agrees (inc e) := by
  intro s
  obtain ⟨d,b⟩ := h.horizontal s
  refine ⟨d,fun w c => ?_⟩
  obtain ⟨v,f,l,u,g,r,t,e,z⟩ := b w c
  exact ⟨v,f,l,u,g,r,t,e,z,D.local_id e z⟩

theorem Operations.mask (d b : ℕ) :
    ∃ j, ∀ w, j ≤ C.pay w → ∀ a : T.Env (D.key w),
      ∃ v, ∃ f : C.G.Hom w v, b ≤ C.pay v ∧
        ∃ t, Mask.OK d t ((D.send f).env a) := by
  induction d generalizing b with
  | zero =>
    obtain ⟨j,o⟩ := h.hop b
    refine ⟨j,fun w l a => ?_⟩
    obtain ⟨v,f,_,u,g,p,_,e,_,z⟩ := o w l
    refine ⟨u,C.G.comp f g,p,?_⟩
    rw [Change.env_eq _ (D.comp _ _),Change.env_comp,Change.env_eq _ z]
    exact ⟨_,Mask.begin _ _⟩
  | succ d ih =>
    obtain ⟨k,o⟩ := h.hop b
    obtain ⟨j,g⟩ := ih k
    refine ⟨j,fun w l a => ?_⟩
    obtain ⟨v,f,q,u,t⟩ := g w l a
    obtain ⟨v',r,_,y,m,p,_,e,_,z⟩ := o v q
    refine ⟨y,C.G.comp (C.G.comp f r) m,p,?_⟩
    rw [Change.env_eq _ (D.comp _ _),Change.env_comp,Change.env_eq _ (D.comp f r),
      Change.env_comp,Change.env_eq _ z]
    exact ⟨_,(t.move _).next e⟩

theorem Operations.allocate : Allocate D.rights m where
  mark t h := Mask.OK.drop t h
  newN b := Mask.OK.number b
  newR b := Mask.OK.real b
  keep := fun {_ _ _} f {_ _} b => Mask.OK.move b (D.send f)
  prepare d b := by
    obtain ⟨j,e⟩ := h.mask d b
    exact ⟨j,fun w a q => e w q a⟩
  nMake k p _ b := by
    obtain ⟨d,e⟩ := h.vertical b
    refine ⟨d,?_⟩
    intro w a l
    obtain ⟨v,f,q,o,j⟩ := e w l
    refine ⟨v,f,q,named o k p a,?_⟩
    intro u g n
    have r : D.useN (w:=v) k p (named o k p a) (((D.send f).env a).number n) :=
      ⟨_,o,_,rfl,D.send f,j,n,rfl⟩
    exact h.sendN g r
  rMake k p _ b := by
    obtain ⟨d,e⟩ := h.horizontal b
    refine ⟨d,?_⟩
    intro w a l
    obtain ⟨v,f,_,z,j,q,_,o,t⟩ := e w l
    let d := (D.send f).env a
    refine ⟨z,C.G.comp f j,q,named o k p d,?_⟩
    intro u g x
    obtain ⟨v,b,y⟩ := h.auth g (ahead o) (D.send j) t
    change D.useR (w:=u) k p ((D.send g).name (named o k p d))
      (((D.send g).env ((D.send (C.G.comp f j)).env a)).real x)
    refine ⟨_,_,_,Change.named _ _ _ _ _,v,b,x,?_⟩
    rw [← Change.env_comp ((D.send g).sub (ahead o)) v,Change.env_eq _ y,Change.env_comp,
      Change.env_eq _ (D.comp f j),Change.env_comp]

#print axioms Operations.allocate
end GapStudy.Refutation.Atlas
