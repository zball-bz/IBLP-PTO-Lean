import KPLevels.Certificates
import OneYTruth.Gap.TruthUnique
/- Adapted from OneYTruth/Gap/TruthUnique.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/

namespace OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Reduct Formula Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {a d f n p v t s b : U}

open GapStudy.Separation BoundedDef
namespace Parse

theorem Node.kp_unique (H : GapStudy.Separation.Core V) {k j : ℕ} {m q : U}
    (l : Node V f n k p) (r : Node V f m j q) : n = m ∧ k = j ∧ p = q := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,x,y,z⟩ := r
  obtain ⟨e,rfl⟩ := a.injective x
  obtain ⟨rfl,u⟩ := b.injective y
  exact ⟨e,H.different_tags c z,u⟩

theorem Good.kp_args (H : GapStudy.Separation.Core V) {k : ℕ} (g : Good V b f) (h : Node V f n k p) :
    Args V b n p k := by
  obtain ⟨m,q,_,u⟩ := g
  rcases u with ⟨l|l,y⟩|⟨l,y⟩|⟨l,y⟩|⟨l,y⟩ <;>
    obtain ⟨rfl,rfl,rfl⟩ := h.kp_unique H l <;> exact y

end Parse

namespace Truth
open Parse

theorem Eval.kp_move (H : GapStudy.Separation.Core V) (g : Good V b f) (m : Mem V v d)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V d t s u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V d t s u)
    (eval : Eval V a d t f v n) : Eval V a d s f v n := by
  obtain ⟨q,r⟩ := eval
  refine ⟨q,?_⟩
  rcases r with u|u|⟨k,h⟩|⟨k,i,j,h,l,r⟩|⟨k,x,w,u,e,l,r⟩
  · exact .inl u
  · exact .inr (.inl u)
  · have child : Child V b n q := g.kp_args H k
    exact .inr (.inr (.inl ⟨k,fun z => h ((four _ child.1
      (k.down (i := 0) rfl) _ m).mpr z)⟩))
  · have fork : Fork V b n q := g.kp_args H k
    obtain ⟨i',j',h',l',r'⟩ := fork
    obtain ⟨rfl,rfl⟩ := h.injective h'
    exact .inr (.inr (.inr (.inl ⟨k,i,j,h,
      (six _ l'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) h (.inl rfl) rfl)) _ m).mp l,
      (six _ r'.1 (k.down (i := 2) (Parse.Descent.below (k := 0) h (.inr rfl) rfl)) _ m).mp r⟩)))
  · have quant : Quant V b n q := g.kp_args H k
    obtain ⟨_,_,p,_⟩ := quant
    exact .inr (.inr (.inr (.inr ⟨k,x,w,u,e,l,(four _ p (k.down (i := 0) rfl) _ e).mp r⟩)))

theorem RowTest.kp_climb (H : GapStudy.Separation.Core V) (h : RowTest V a d t)
    (k : RowTest V a d s) (g : Good V b f)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Agree V d t s u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Agree V d t s u) :
    Agree V d t s f := by
  intro v m
  constructor
  · intro e
    obtain ⟨n,z⟩ := h.admits e
    exact (k.2.2 _ _ _ z).mpr (Eval.kp_move H g m four six ((h.2.2 _ _ _ z).mp e))
  intro e
  obtain ⟨n,z⟩ := k.admits e
  exact (h.2.2 _ _ _ z).mpr (Eval.kp_move H g m (fun u p q => (four u p q).rev)
    (fun u p q => (six u p q).rev) ((k.2.2 _ _ _ z).mp e))

variable [Nonempty U]
theorem RowTest.kp_agree (H : GapStudy.Separation.Core V) (h : RowTest V a d t)
    (k : RowTest V a d s) (l : Well V f n) : Agree V d t s f := by
  obtain ⟨_,b,m,g⟩ := l
  have d0 : BoundedDef.Def V {id} (fun x => Mem V x b → Agree V d t s x) := by
    unfold Agree
    kp_form
  have e := H.descend d0 fun x four six p =>
    h.kp_climb H k (g _ p) (fun _ a r => four _ r a) (fun _ a r => six _ r a)
  exact e _ m

theorem RowTest.kp_subset (H : GapStudy.Separation.Core V) (h : RowTest V a d t)
    (k : RowTest V a d s) (z : U) (m : Mem V z t) : Mem V z s := by
  obtain ⟨f,v,n,p,l,_,w⟩ := h.2.1 _ m
  obtain ⟨u,g,q⟩ := (h.kp_agree H k w v l).mp ⟨z,m,p⟩
  exact (H.same_pair q p) ▸ g

theorem kp_row_unique (H : GapStudy.Separation.Core V) (h : RowTest V a d t)
    (k : RowTest V a v s) : d = v ∧ t = s := by
  have e := H.ext d v fun z => (h.1.1 z).trans (k.1.1 z).symm
  subst v
  exact ⟨rfl,H.ext _ _ fun z => ⟨h.kp_subset H k z,k.kp_subset H h z⟩⟩

#print axioms kp_row_unique

end Truth
end OmegaY.PTO.Gap.Thin
