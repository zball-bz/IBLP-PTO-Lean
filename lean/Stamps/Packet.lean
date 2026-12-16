import Stamps.Distribution

/-! Public equality of labels does not reveal a declaration. A stored
explicit definition can be reopened along a different continuation of
the path only when its marker and birth data match. -/
namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive
variable {C : Scale} {T : Lineage} {m : ℕ} (D : Atlas C T m)
  {u v w : C.G.W}

def packet : D.stock.Request u → D.stock.Fact w → Prop
  | .nums k p X a, .member n Y =>
    ∃ o, ∃ e : T.Old o (D.key u), ∃ y, ∃ i : T.Old y (D.key w),
    ∃ d, ∃ c : T.Change o (D.key u), ∃ l : T.Change o y,
      D.arc m c ∧ D.Link l ∧ X=named e k p d ∧
      a=(c.env d).number n ∧ Y=named i k p (l.env d)
  | .sets k p F a, .element X G =>
    ∃ o, ∃ e : T.Here o (D.key u), ∃ y, ∃ i : T.Here y (D.key w),
    ∃ d, ∃ c : T.Change o (D.key u), ∃ l : T.Change o y, ∃ z : T.Real o,
      D.arc m c ∧ D.Link l ∧ F=named e k p d ∧
      a=(c.env d).real (c.name z) ∧ G=named i k p (l.env d) ∧
      X=(inc i).name (l.name z)
  | .gate p t a, .gate r s b =>
    p=r ∧ ∃ o, ∃ e : T.Here o (D.key u), ∃ y, ∃ i : T.Here y (D.key w),
    ∃ d t', ∃ l : T.Change o y, D.Link l ∧ Mask.Slot t a p.depth e t' d ∧
      Mask.Slot s b p.depth i (l.mask t') (l.env d)
  | .command k p a, .command j r b =>
    k=j ∧ p=r ∧ p.depth ≤ m ∧ ∃ c : T.Change (D.key u) (D.key w),
      D.arc p.depth c ∧ b=c.env a
  | _, _ => False

def basic (q : Presented) : D.stock.Fact w → Prop
  | .member n X => X = nil _ _ ∧ Answer.old q (D.clock.height w) n
  | _ => False

abbrev store (q : Presented) : Storage D.stock D.clock where
  rights := D.rights
  basic := fun {_} x => D.basic q x
  saved := fun {u w} a b => D.stored u w ∧ D.packet a b

def external (q : Presented) : (D.store q).External q where
  E _ := nil _ _
  map := fun _ _ _ => rfl
  answer := fun _ _ => and_iff_right rfl
  clean := by
    intro u w p n e
    have t := e.2
    cases p with
    | nums =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,b⟩ := t
      exact not_nil _ _ _ _ b.symm
    | _ => exact t

theorem exclusive (q : Presented) (p : D.stock.Request w) (t : D.rights.allowed m p) :
    ¬ (D.store q).basic p.public := by
  cases p with
  | nums =>
    obtain ⟨_,_,_,a,_⟩ := t.2
    exact fun e => not_nil _ _ _ _ (a.symm.trans e.1)
  | _ => exact id

variable {D}

/-- An ordinary horizontal advance stores any authorized item. -/
theorem place {p : D.stock.Request u} (h : D.rights.allowed m p)
    (f : C.G.Hom u v) (t : T.Here (D.key u) (D.key v)) (l : D.arc m (D.send f)) :
    D.packet p (p.public.map f) := by
  have i := D.local_id t l
  cases p with
  | nums k p X a =>
    obtain ⟨o,e,d,rfl,c,z,n,rfl⟩ := h.2
    refine ⟨o,e,o,below_here e t,d,c,Change.ident _,z,D.link_id _,rfl,rfl,?_⟩
    change (D.send f).name _ = _
    rw [Change.env_id]
    exact Subtype.ext ((congrArg Subtype.val ((D.send f).name_eq i _)).trans (inc_name _ _))
  | sets k p F a =>
    obtain ⟨o,e,d,rfl,c,z,x,rfl⟩ := h.2
    let y := withdraw e x
    have u : c.name y = x := ((c.name_eq (D.local_id e z) y).trans (inc_out e x))
    refine ⟨o,e,o,below_here e t,d,c,Change.ident _,y,z,D.link_id _,rfl,by rw [u],?_,?_⟩
    · rw [Change.env_id]
      exact Subtype.ext ((congrArg Subtype.val ((D.send f).name_eq i _)).trans (inc_name _ _))
    change (D.send f).name x = _
    rw [Change.name_id,(D.send f).name_eq i]
    exact Subtype.ext ((inc_name _ _).trans (inc_name (below_here e t) y).symm)
  | gate p t' a =>
    obtain ⟨o,e,s,d,b⟩ := h.2 _ le_rfl
    refine ⟨rfl,o,e,o,below_here e t,d,s,Change.ident _,D.link_id _,b,?_⟩
    change Mask.Slot ((D.send f).mask t') ((D.send f).env a) _ _ _ _
    rw [Change.mask_eq _ i,Change.env_eq _ i,Change.mask_id,Change.env_id]
    have j := b.move (inc t)
    change Mask.Slot _ _ _ (below_here e t) ((Change.ident o).mask s) ((Change.ident o).env d) at j
    rwa [Change.mask_id,Change.env_id] at j
  | command k p a => exact ⟨rfl,rfl,h,D.send f,D.weaken l h,rfl⟩

theorem Operations.save (h : D.Operations) (q : Presented) (b : ℕ) :
    ∃ d, ∀ ⦃w⦄ (p : D.stock.Request w), D.rights.allowed m p → d ≤ C.pay w →
    ∃ u, ∃ f : C.G.Hom w u, b ≤ C.pay u ∧ ∃ v, ∃ g : C.G.Hom w v,
    b ≤ C.pay v ∧ (D.store q).saved (p.map f) (p.public.map g) := by
  obtain ⟨d,j⟩ := h.horizontal b
  refine ⟨d,?_⟩
  intro w p a u
  obtain ⟨y,f,l,z,g,t,r,o,c⟩ := j w u
  refine ⟨y,f,l,z,C.G.comp f g,t,r,?_⟩
  rw [Supplies.Fact.map_comp,← Supplies.Request.public_map]
  exact place (h.permit _ a) g o c

#print axioms Operations.save
end GapStudy.Refutation.Atlas
