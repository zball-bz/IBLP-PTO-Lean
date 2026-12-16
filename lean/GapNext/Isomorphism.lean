import GapNext.Lift

/-! Bounded induction on the entire common interval of offsets.
Equality in the forward direction uses that every small element
has a name. The converse uses a retained distinguishing element. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


namespace Hull
variable {S L : Tower H P q}

theorem member_prior (S : Tower H P q) (mi : Levels.Through V q i) (ji : Levels.Before V j i)
    (a : Mem V x (S.L i)) (b : Mem V z x) : Mem V z (S.L j) := by
  obtain ⟨_,_,_,f⟩ := (S.step ji mi).1 x a
  exact ((f _).mp b).1

theorem Rel.at_zero (a : Rel S L i x y) (e : Index.Zero V i) : x=y := by
  obtain ⟨z,_,p,q⟩ := a
  rcases p.2 with ⟨_,_,l⟩|⟨j,m,_⟩
  · exact (p.1.literal l).1.trans (q.1.literal l).1.symm
  exact (e j m).elim

theorem Rel.at_limit (a : Rel S L i x y) (mi : Levels.Through V q i)
    (ne : ¬Index.Zero V i) (lim : ¬∃ j, Levels.Before V j i) :
    ∃ j, Mem V j i ∧ Rel S L j x y := by
  obtain ⟨z,m,p,r⟩ := a
  rcases p.2 with h|⟨k,l,w⟩
  · obtain ⟨j,t⟩ := not_forall_not.mp ne
    exact ⟨j,t,z,m,⟨p.1,.inl h⟩,r.1,.inl h⟩
  obtain ⟨j,t,v⟩ := PacketTower.succ H (mi.ord S.ord) l
  have b := t.resolve_right (by rintro rfl; exact lim ⟨k,v⟩)
  have e : Early H z j := .inr ⟨k,v.1,w⟩
  exact ⟨j,b,z,m,⟨p.1,e⟩,r.1,e⟩

variable (h : Hull S L)
include h

theorem forward_eq (mi : Levels.Through V q i) (ji : Levels.Before V j i) (prev : Iso S L j)
    (xy : Rel S L i x y) (xz : Rel S L i x z) : y=z := by
  have m : Levels.Through V q j := .inl (mi.down S.ord ji.1)
  apply Check.ext H
  intro u
  constructor
  · intro b
    obtain ⟨_,t⟩ := h.from_right m prev.names (member_prior L mi ji (xy.right mi) b)
    exact (h.old_mem mi ji prev t xz).mp ((h.old_mem mi ji prev t xy).mpr b)
  intro b
  obtain ⟨_,t⟩ := h.from_right m prev.names (member_prior L mi ji (xz.right mi) b)
  exact (h.old_mem mi ji prev t xy).mp ((h.old_mem mi ji prev t xz).mpr b)

theorem backward_sub (mi : Levels.Through V q i) (ji : Levels.Before V j i)
    (prev : Iso S L j) (xy : Rel S L i x y) (zy : Rel S L i z y) :
    PacketTower.Below V x z := by
  intro u b
  by_contra no
  obtain ⟨v,l,e,k⟩ := h.distinguish xy.kept zy.kept ⟨u,b,no⟩
  have m : Levels.Through V q j := .inl (mi.down S.ord ji.1)
  obtain ⟨_,t⟩ := h.from_left m prev.names (member_prior S mi ji (xy.left mi) l) k
  exact e ((h.old_mem mi ji prev t zy).mpr ((h.old_mem mi ji prev t xy).mp l))

theorem backward_eq (mi : Levels.Through V q i) (ji : Levels.Before V j i)
    (prev : Iso S L j) (xy : Rel S L i x y) (zy : Rel S L i z y) :
    x=z := Check.ext H _ _ fun u =>
      ⟨h.backward_sub mi ji prev xy zy u,h.backward_sub mi ji prev zy xy u⟩

theorem step (mi : Levels.Through V q i) (ji : Levels.Before V j i)
    (names : Agreement S L i) (prev : Iso S L j) : Iso S L i := by
  have m : Levels.Through V q j := .inl (mi.down S.ord ji.1)
  refine ⟨names,?_⟩
  intro x y u v xy uv
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro rfl
    exact h.forward_eq mi ji prev xy uv
  · rintro rfl
    exact h.backward_eq mi ji prev xy uv
  · intro p
    obtain ⟨y',t⟩ := h.from_left m prev.names (member_prior S mi ji (uv.left mi) p) xy.kept
    obtain rfl := h.forward_eq mi ji prev xy (t.weaken ji.1 mi)
    exact (h.old_mem mi ji prev t uv).mp p
  intro p
  obtain ⟨x',t⟩ := h.from_right m prev.names (member_prior L mi ji (uv.right mi) p)
  obtain rfl := h.backward_eq mi ji prev xy (t.weaken ji.1 mi)
  exact (h.old_mem mi ji prev t uv).mpr p

theorem iso (m : Levels.Through V q i) : Iso S L i := by
  refine PacketTower.induction H S.ord (iso_small S L) ?_ _ m
  intro i mi ih
  have names := h.agreement mi ih
  by_cases e : Index.Zero V i
  · refine ⟨names,?_⟩
    intro x y u v r s
    obtain rfl := r.at_zero e
    obtain rfl := s.at_zero e
    exact ⟨Iff.rfl,Iff.rfl⟩
  by_cases b : ∃ j, Levels.Before V j i
  · obtain ⟨j,l⟩ := b
    exact h.step mi l names (ih j l.1)
  refine ⟨names,?_⟩
  intro x y u v r s
  obtain ⟨j,mj,p⟩ := r.at_limit mi e b
  obtain ⟨k,mk,t⟩ := s.at_limit mi e b
  have o := mi.ord S.ord
  rcases PacketTower.compare H (PairLex.member_ord o mj) (PairLex.member_ord o mk) with l|rfl|l
  · exact (ih k mk).pair (p.weaken l (.inl (mi.down S.ord mk))) t
  · exact (ih _ mk).pair p t
  exact (ih j mj).pair p (t.weaken l (.inl (mi.down S.ord mj)))

theorem all_truth (m : Levels.Through V q i) (f0 : Parse.Well V f n) :
    Read S L i f := h.tarski m (h.iso m) f0

theorem unchanged (m : Levels.Through V q i) (r : Rel S L i x y)
    (a : Mem V p L.root) (sub : PacketTower.Below V x p) : x=y := by
  have ok := h.iso m
  apply Check.ext H
  intro u
  constructor
  · intro t
    exact (h.fixed_member ok r (h.small.trans _ a _ (sub _ t))).mp t
  intro t
  have small := L.trans m _ (r.right m) _ t
  obtain ⟨v,b⟩ := h.from_right m ok.names small
  have e := sub v ((ok.pair b r).2.mpr t)
  have q := h.small.trans _ a _ e
  have f := (ok.pair b (h.fixed q i)).1.mp rfl
  exact f ▸ (ok.pair b r).2.mpr t

end Hull
#print axioms Hull.step
#print axioms Hull.iso
#print axioms Hull.all_truth
#print axioms Hull.unchanged
end GapStudy.GapNext

