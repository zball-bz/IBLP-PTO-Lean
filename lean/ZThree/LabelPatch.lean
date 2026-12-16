import ZThree.PlayDefense

/-! Replacing the distinguished endpoint label is a graph
operation that preserves all keys. No reordering or transformation
of the graph-valued labels takes place. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {S : Space D} {L : M.N → Prop} {f : M.N → Obj D}
noncomputable section

def Recolours (s u g : Obj D) (i y : Obj D) :=
  ∃ x, At g i x ∧ replaceAt s u x=y

theorem new_bound {z : Obj D} (q : Recolours s u g i z) :
    before i g ∧ before z (pair g u) := by
  obtain ⟨x,k,rfl⟩ := q
  refine ⟨k.bounds.1,?_⟩
  unfold replaceAt
  split
  · exact (before_pair _ _).2
  exact trans k.bounds.2 (before_pair _ _).1

theorem recolour_graph (a : W.has s) (b : W.has u) (p : W.has g) :
    ∃ h, W.has h ∧ exactGraph (Recolours s u g) h := by
  refine builds p (Scope.pair p b) ?_ (fun _ _ q => new_bound q)
  intro X τ i y k q
  refine (exEarlier (P:=fun z x => At g (i z) x ∧
      ((x=s ∧ u=y z) ∨ (x≠s ∧ x=y z))) (Mark.const p) ?_).congr ?_
  · intro Y υ π m x t
    have d := t.eq (Mark.const a)
    exact ((Mark.const p).entry (m.mark k) t).and ((d.and ((Mark.const b).eq
      (m.mark q))).or (d.neg.and (t.eq (m.mark q))))
  intro z
  refine exists_congr fun x => ?_
  exact (and_iff_right_of_imp fun v => v.1.bounds.2).trans
    (and_congr Iff.rfl (by unfold replaceAt;split <;> tauto))

def patch (s u g : Obj D) :=
  (recolour_graph (W:=Scope.all) (s:=s) (u:=u) (g:=g) trivial trivial trivial).choose

theorem patch_eq (s u g : Obj D) : exactGraph (Recolours s u g) (patch s u g) :=
  (recolour_graph (W:=Scope.all) (s:=s) (u:=u) (g:=g) trivial trivial trivial).choose_spec.2

theorem patch_owned (a : W.has s) (b : W.has u) (p : W.has g) : W.has (patch s u g) := by
  obtain ⟨h,q,m⟩ := recolour_graph a b p
  exact m.unique (patch_eq _ _ _) ▸ q

theorem patch_at : At (patch s u g) i j ↔ ∃ x, At g i x ∧ replaceAt s u x=j :=
  (patch_eq _ _ _).2 _ _

theorem Writes.patch (p : Writes (natObj D) L f g) (s u : Obj D) :
    Writes (natObj D) L (fun i => replaceAt s u (f i)) (Lab.patch s u g) := by
  intro z
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := (patch_eq _ _ _).1 _ h
    obtain ⟨w,m,rfl⟩ := patch_at.mp h
    obtain ⟨i,b,e⟩ := (p _).mp m
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact ⟨i,b,rfl⟩
  rintro ⟨i,b,rfl⟩
  exact patch_at.mpr ⟨_,p.entry b,rfl⟩

end
#print axioms Writes.patch
end GapStudy.ThreeSort.Local.Obj.Lab
