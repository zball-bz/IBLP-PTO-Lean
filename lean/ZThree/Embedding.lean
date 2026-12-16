import ZThree.Coherence

/-! Initial maps of the labelled hierarchies. A single admitted
binary graph witnesses each map. Uniqueness on common source names
is equivalent to rigidity of an initial well-order embedding and
is proved by induction internal to the source. -/
namespace GapStudy.ThreeSort.Local.View
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {B : Alphabet M}
  {S T U : View M} {R V : M.R → M.R → Prop} {a b c d x y : M.R}

structure Emb (S T : View M) (R : M.R → M.R → Prop) : Prop where
  small : Binary (M:=M) R
  src : ∀ x y, R x y → S.has x
  tgt : ∀ x y, R x y → T.has y
  full : ∀ x, S.has x → ∃ y, R x y
  edge : ∀ x y z w, R x y → R z w → (S.mem x z ↔ T.mem y w)
  order : ∀ x y z w, R x y → R z w → (S.lt x z ↔ T.lt y w)
  down : ∀ x y, R x y → ∀ z, T.lt z y → ∃ w, R w z

namespace Emb

theorem of_iso (h : Iso S T R) (t : Good B T) (q : Binary (M:=M) R) : Emb S T R :=
  ⟨q,h.left,h.right,h.forth,h.edge,h.order,
    fun _ _ _ _ l => h.back _ (t.restricted _ _ l).1⟩

theorem of_initial (s : Good B S) (h : Initial S T) (d : Defined S) :
    Emb S T (fun x y => S.has x ∧ x=y) where
  small := fun a b => (d.has a).and (Simple.eqR a b)
  src _ _ p := p.1
  tgt _ _ p := p.2 ▸ h.has _ p.1
  full _ t := ⟨_,t,rfl⟩
  edge := by rintro x _ y _ ⟨_,rfl⟩ ⟨m,rfl⟩;exact h.mem x y m
  order := by rintro x _ y _ ⟨_,rfl⟩ ⟨m,rfl⟩;exact h.lt x y m
  down := by
    rintro x _ ⟨a,rfl⟩ y l
    exact ⟨y,(s.restricted _ _ ((h.lt _ _ a).mpr l)).1,rfl⟩

theorem compose (r : Emb S T R) (s : Emb T U V) :
    Emb S U (fun x z => ∃ y, R x y ∧ V y z) where
  small := by
    intro X Γ x y p q
    refine exR ?_
    intro Y Δ π m z t
    exact (r.small (m.real p) t).and (s.small t (m.real q))
  src := by rintro _ _ ⟨_,p,_⟩; exact r.src _ _ p
  tgt := by rintro _ _ ⟨_,_,q⟩; exact s.tgt _ _ q
  full := by
    intro x a
    obtain ⟨y,p⟩ := r.full _ a
    obtain ⟨z,q⟩ := s.full y (r.tgt _ _ p)
    exact ⟨z,y,p,q⟩
  edge := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (r.edge _ _ _ _ a c).trans (s.edge _ _ _ _ b d)
  order := by
    rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    exact (r.order _ _ _ _ a c).trans (s.order _ _ _ _ b d)
  down := by
    rintro _ _ ⟨_,p,q⟩ _ l
    obtain ⟨_,u⟩ := s.down _ _ q _ l
    obtain ⟨_,m⟩ := r.down _ _ p _ ((s.order _ _ _ _ u q).mpr l)
    exact ⟨_,_,m,u⟩

theorem inject (h : Emb S T R) (s : Good B S) (t : Good B T)
    (p : R x b) (q : R y b) : x=y := by
  have e := t.linear.irrefl _ (h.tgt _ _ p)
  rcases s.linear.tri _ _ (h.src _ _ p) (h.src _ _ q) with l|l|l
  · exact (e ((h.order _ _ _ _ p q).mp l)).elim
  · exact l
  exact (e ((h.order _ _ _ _ q p).mp l)).elim

theorem unique (h : Emb S T R) (k : Emb S T V) (s : Good B S) (t : Good B T)
    (p : R a x) (q : V a y) : x=y := by
  let P := fun i => ∀ x y, R i x → V i y → x=y
  have z : Simple (realCtx M) P := by
    refine allR ?_
    intro X Γ π m b u
    refine allR ?_
    intro Y Δ ρ n c d
    have i := (m.trans n).real (realId M)
    exact (h.small i (n.real u)).imp ((k.small i d).imp (Simple.eqR (n.real u) d))
  refine s.wf.simple B.low z ?_ a (h.src _ _ p) x y p q
  intro i a ih u v r w
  rcases t.linear.tri _ _ (h.tgt _ _ r) (k.tgt _ _ w) with l|l|l
  · obtain ⟨b,f⟩ := k.down _ _ w _ l
    have low := (k.order _ _ _ _ f w).mpr l
    have d := k.src _ _ f
    obtain ⟨c,m⟩ := h.full b d
    obtain rfl := ih b d low c u m f
    exact (t.linear.irrefl _ (h.tgt _ _ m) ((h.order _ _ _ _ m r).mp low)).elim
  · exact l
  obtain ⟨b,f⟩ := h.down _ _ r _ l
  have low := (h.order _ _ _ _ f r).mpr l
  have d := h.src _ _ f
  obtain ⟨c,m⟩ := k.full b d
  obtain rfl := ih b d low v c f m
  exact (t.linear.irrefl _ (k.tgt _ _ m) ((k.order _ _ _ _ m w).mp low)).elim

theorem child (h : Emb S T R) (t : Good B T) (p : R x y) (q : T.mem a y) :
    ∃ b, S.mem b x ∧ R b a := by
  obtain ⟨b,l⟩ := h.down _ _ p a (t.bound _ _ q).2.2
  exact ⟨b,(h.edge _ _ _ _ l p).mpr q,l⟩

theorem encode (h : Emb S T R) (B : Alphabet M) : ∃ F, B.edge F = R := by
  obtain ⟨F,q⟩ := binary_family B h.small
  exact ⟨F,funext fun _ => funext fun _ => propext (q _ _)⟩

end Emb
#print axioms Emb.unique
#print axioms Emb.compose
#print axioms Emb.child
end GapStudy.ThreeSort.Local.View
