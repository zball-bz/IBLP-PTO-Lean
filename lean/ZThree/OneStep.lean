import ZThree.Successor

/-! A single extension step and all its witnessed label maps.
A clause at a supplied stage can be evaluated in the next one. -/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Program Ledger Space
variable {M : Model} {B : Alphabet M} {H : Height B}
    {D : Basis M} {S T : Space D} {x y : M.R}
noncomputable section

namespace Height

theorem old_below_tip (H : Height B) (x : M.R) :
    H.succ.lt x (tip B) ↔ ∃ y, H.has y ∧ lift B y=x := by
  rw [succ_order]
  exact ⟨fun ⟨_,a,b,_⟩ => ⟨_,a,b⟩,fun ⟨_,a,b⟩ => ⟨_,a,b,.inl rfl⟩⟩

theorem inclusion (H : Height B) : Initial H H.succ (fun x y => H.has x ∧ lift B x=y) := by
  constructor
  · exact fun a b => (H.has_def a).and (B.pair_def (Term.const _) a b)
  · rintro x _ ⟨a,rfl⟩
    exact ⟨a,(H.succ_has _).mpr (.inr ⟨_,a,rfl⟩)⟩
  · rintro x _ ⟨a,rfl⟩ z h l
    exact ⟨_,(H.succ_order _ _).mpr ((lift_lt h a).mpr l),h,rfl⟩
  rintro x _ ⟨a,rfl⟩ z _ l
  obtain ⟨y,h,rfl,v⟩ := (H.succ_order _ _).mp l
  exact ⟨_,(lift_lt h a).mp ⟨_,h,rfl,v⟩,h,rfl⟩

theorem successor_cut (H : Height B) : Eqv H (H.succ.cut (tip B)) := by
  apply (ident_cut _ _ _ H.has_tip).mpr
  obtain ⟨F,h,e⟩ := coded H.inclusion
  exact ⟨F,⟨h,by rw [e];exact fun _ a => ⟨_,a,rfl⟩⟩,fun x _ =>
    by rw [e]; exact old_below_tip H x⟩

theorem strict_succ (H : Height B) : Lt H H.succ :=
  lt_iff_cut.mpr ⟨_,H.has_tip,H.successor_cut⟩

end Height

namespace Space
def next (S : Space D) := ofHeight D S.h.succ

theorem rises (S : Space D) : S < S.next := S.h.strict_succ

theorem le_next (S : Space D) : S ≤ S.next := S.h.strict_succ.1

def old (S : Space D) := prior S.next.h S.next.g (Height.tip D.B)

theorem old_iso (S : Space D) :
    ∃ F, View.Iso S.model S.old (D.B.edge F) :=
  initial_type D.t S.valid S.next.valid S.h.has_tip S.h.successor_cut

theorem old_initial (S : Space D) : View.Initial S.old S.next.model :=
  S.next.valid.initial S.h.has_tip

theorem old_good (S : Space D) : View.Good D.B S.old :=
  S.next.valid.earlier_good _ S.h.has_tip

theorem old_image (a : S.Label) : S.old.has (move S.le_next a).val := by
  obtain ⟨F,u⟩ := old_iso S
  obtain ⟨y,q⟩ := u.forth _ a.property
  have b := u.right _ _ q
  let t : S.next.Label := ⟨_,S.old_initial.has _ b⟩
  have e := View.Emb.of_iso u S.old_good (fun x y => D.B.edge_def (Term.const F) x y)
  have i := View.Emb.of_initial S.old_good S.old_initial (prior_fixed _ _ _)
  have k := move_eq S.le_next a t (e.compose i) ⟨y,q,b,rfl⟩
  rw [k]
  exact b

theorem old_onto {y : M.R} (u : S.old.has y) :
    ∃ a : S.Label, (move S.le_next a).val=y := by
  obtain ⟨F,r⟩ := old_iso S
  obtain ⟨x,p⟩ := r.back _ u
  let t : S.next.Label := ⟨_,S.old_initial.has _ u⟩
  let a : S.Label := ⟨x,r.left _ _ p⟩
  have e := View.Emb.of_iso r S.old_good (fun x y => D.B.edge_def (Term.const F) x y)
  have i := View.Emb.of_initial S.old_good S.old_initial (prior_fixed _ _ _)
  exact ⟨a,congrArg Subtype.val (move_eq S.le_next a t (e.compose i) ⟨_,p,u,rfl⟩)⟩

theorem first_map (S : Space D) :
    View.Iso S.model S.old (D.B.edge (graph S.le_next)) := by
  let h := emb S.le_next
  have r (x y) (b : D.B.edge (graph S.le_next) x y) : S.old.has y := by
    let a : S.Label := ⟨x,h.src _ _ b⟩
    have v : (move S.le_next a).val = y :=
      h.unique h S.good S.next.good (mapped _ a) b
    exact v ▸ old_image a
  refine ⟨⟨h.src,r,h.full,?_,?_⟩,?_,?_⟩
  · intro y v
    obtain ⟨a,e⟩ := old_onto v
    exact ⟨_,e ▸ mapped S.le_next a⟩
  · rintro x y z w p q
    constructor
    · rintro rfl
      exact h.unique h S.good S.next.good p q
    rintro rfl
    exact h.inject S.good S.next.good p q
  · exact fun _ _ _ _ p q => (h.edge _ _ _ _ p q).trans (S.old_initial.mem _ _ (r _ _ q)).symm
  exact fun _ _ _ _ p q => (h.order _ _ _ _ p q).trans (S.old_initial.lt _ _ (r _ _ q)).symm

end Space
#print axioms Height.successor_cut
#print axioms Space.old_iso
#print axioms Space.first_map
end
end GapStudy.ThreeSort.Local
