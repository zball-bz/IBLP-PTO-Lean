import ZThree.Ordinals

/-! Each element is a member of a unique stratum. Its elements
belong to earlier strata. This identifies every internal ordinal
with an initial cut of the height on which it is represented. -/
namespace GapStudy.ThreeSort.Local
open Ledger Program Space
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {D : Basis M} {S T : Space D} {i j : M.R}
    {x y : Obj D} {a : S.Label}
noncomputable section

namespace Space
def atPoint (S : Space D) (i : M.R) := ofHeight D (S.h.cut i)
theorem at_lt (h : S.h.has i) : S.atPoint i < S := Height.cut_lt h
theorem at_le (h : S.h.has i) : S.atPoint i ≤ S := (at_lt h).1
theorem at_lt_at (h : S.h.has i) (k : S.h.has j) :
    S.atPoint i < S.atPoint j ↔ S.h.lt i j := Height.lt_cut h k

theorem at_image (h : S.h.has i) (b : S.Label) :
    (∃ a, move (at_le h) a=b) ↔ (prior S.h S.g i).has b.val := by
  obtain ⟨F,u⟩ := initial_type D.t (S.atPoint i).valid S.valid h
    (Height.Eqv.refl _)
  have d := S.valid.earlier_good _ h
  have r := View.Emb.of_iso u d (fun x y => D.B.edge_def (Term.const F) x y)
  have g := r.compose (View.Emb.of_initial d (S.valid.initial h) (prior_fixed _ _ _))
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨y,l⟩ := u.forth _ a.property
    have p := u.right _ _ l
    let c : S.Label := ⟨_,(S.valid.initial h).has _ p⟩
    rw [move_eq _ a c g ⟨_,l,p,rfl⟩]
    exact p
  intro p
  obtain ⟨x,l⟩ := u.back _ p
  exact ⟨⟨_,u.left _ _ l⟩,move_eq _ _ _ g ⟨_,l,p,rfl⟩⟩

def Born (S : Space D) (a : S.Label) (i : M.R) := S.h.has i ∧ (row D.B S.g i).has a.val

theorem birth (a : S.Label) : ∃ i, S.Born a i := a.property

theorem Born.unique (h : S.Born a i) (k : S.Born a j) : i=j :=
  (Section.full S.h).birth S.valid.sound h.1 h.2 k.1 k.2

end Space

namespace Obj

theorem inside_cut (h : S.h.has i) (a : S.Label) :
    Inside (S.atPoint i) (place S a) ↔ (prior S.h S.g i).has a.val := by
  rw [←at_image h]
  constructor
  · rintro ⟨p,t⟩
    exact ⟨_,place_injective _ ((place_move (at_le h) p).trans t)⟩
  rintro ⟨p,rfl⟩
  exact ⟨_,(place_move _ _).symm⟩

theorem born_before (b : S.Born a i) (h : S.h.has j) :
    Inside (S.atPoint j) (place S a) ↔ S.h.lt i j := by
  rw [inside_cut h]
  refine ⟨?_,fun t => ⟨i,⟨b.1,t⟩,b.2⟩⟩
  rintro ⟨k,⟨r,w⟩,v⟩
  exact (b.unique ⟨r,v⟩).symm ▸ w

theorem born_out (b : S.Born a i) : ¬Inside (S.atPoint i) (place S a) :=
  fun p => S.h.irrefl _ b.1 ((born_before b b.1).mp p)

theorem born_down (b : S.Born a i) (h : mem x (place S a)) : Inside (S.atPoint i) x := by
  obtain ⟨c,rfl⟩ := Inside.down (S:=S) (y:=place S a) ⟨a,rfl⟩ h
  rw [inside_cut b.1]
  have w := ((Section.full S.h).belongs S.valid.sound b.1 b.2).mp ((mem_at _ _).mp h)
  exact (S.valid.sound i b.1).bound _ _ w |>.1

variable [Adequate D]
theorem born_ordinal (b : S.Born a i) (o : Ordinal (place S a)) :
    place S a=ordinal (S.atPoint i) := by
  have t := ordinal_subset o (ordinal_ord (S.atPoint i)) fun z m =>
    (mem_ordinal _ _).mpr ⟨born_down b m,member_ord o m⟩
  exact t.resolve_left (fun m => born_out b ((mem_ordinal _ _).mp m).1)

theorem trace (S : Space D) (x : Obj D) :
    mem x (ordinal S) ↔ ∃ i, S.h.has i ∧ ordinal (S.atPoint i)=x := by
  refine ⟨?_,?_⟩
  · intro m
    obtain ⟨⟨a,rfl⟩,o⟩ := (mem_ordinal _ _).mp m
    obtain ⟨i,b⟩ := birth a
    exact ⟨i,b.1,(born_ordinal b o).symm⟩
  rintro ⟨i,h,rfl⟩
  exact ordinal_lt.mpr (at_lt h)

theorem all_ordinals (o : Ordinal x) : ∃ S, ordinal S=x := by
  obtain ⟨S,a,rfl⟩ := rep x
  obtain ⟨i,b⟩ := birth a
  exact ⟨_,(born_ordinal b o).symm⟩

theorem name_ordinal (h : S.h.has i) (a : S.Label) :
    place S a = ordinal (S.atPoint i) ↔ Ordinal (place S a) ∧ S.Born a i := by
  refine ⟨fun e => ⟨e.symm ▸ ordinal_ord _,?_⟩,fun ⟨o,b⟩ => born_ordinal b o⟩
  obtain ⟨j,b⟩ := birth a
  have t := born_ordinal b (e.symm ▸ ordinal_ord _)
  have p := Height.cut_injective b.1 h (ordinal_eq.mp (t.symm.trans e))
  exact p ▸ b

end Obj
end
#print axioms Obj.all_ordinals
#print axioms Obj.trace
#print axioms Obj.name_ordinal
end GapStudy.ThreeSort.Local
