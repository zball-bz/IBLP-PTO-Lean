import ZThree.Pullback

/-!
Identify the ordinal represented by a variable height name inside
any common extension containing that ordinal. The point is located
by the birth column of an ordinal, then compared with the input
by a single initial-segment certificate.
-/
namespace GapStudy.ThreeSort.Local.Obj
open OmegaY.PTO.Gap.SetTree (Term)
open Function Space
variable {M : Model} {D : Basis M} {A : Space D}
    {X Y : Type} {Γ : Ctx M X} {S : X → Space D} {x : X → Obj D}
    {i : X → M.R} {H : X → Height D.B}

theorem Address.transitive (s : Visible Γ S) (a : Address Γ S x) :
    Simple Γ (fun w => Trans (x w)) := by
  refine boundedAll s a ?_
  intro Y Δ π m y h
  refine boundedAll (s.comp m) h ?_
  intro Z Θ ρ n z k
  exact k.mem (s.comp (m.trans n)) (a.comp (m.trans n))

theorem Address.ordinal (s : Visible Γ S) (a : Address Γ S x) :
    Simple Γ (fun w => Ordinal (x w)) := by
  refine (a.transitive s).and (boundedAll s a ?_)
  intro Y Δ π m y h
  exact h.transitive (s.comp m)

variable [Adequate D]
noncomputable section

def located (S : Space D) (x : Obj D) (i : M.R) :=
  S.h.has i ∧ x=ordinal (S.atPoint i)

theorem Address.located (s : Visible Γ S) (a : Address Γ S x) (p : Term Γ.real i) :
    Simple Γ (fun w => Obj.located (S w) (x w) (i w)) := by
  have o := a.ordinal s
  obtain ⟨u,h,t⟩ := a
  have v := (Ledger.row_def D.B s.graph p).has.apply h
  refine ((s.height.has p).and (o.and v)).congr fun w => ?_
  unfold Obj.located
  refine and_congr_right fun d => ?_
  rw [←t,name_ordinal d]
  exact and_congr Iff.rfl (and_iff_right d).symm

def represented (D : Basis M) [Adequate D] (H : Height D.B) := ordinal (ofHeight D H)

theorem represented_ord (D : Basis M) [Adequate D] (H : Height D.B) :
    Ordinal (represented D H) := ordinal_ord _

theorem represented_eq {A B : Height D.B} :
    represented D A = represented D B ↔ Height.Eqv A B := ordinal_eq

theorem represented_lt {A B : Height D.B} :
    mem (represented D A) (represented D B) ↔ Height.Lt A B := ordinal_lt

theorem represented_cut (A : Height D.B) (j : M.R) (d : A.has j) :
    mem (represented D (A.cut j)) (represented D A) := represented_lt.mpr (Height.cut_lt d)

theorem names_iff (S : Space D) {u : Obj D} (h : Inside S u) (H : Height D.B) :
    u=represented D H ↔ ∃ i, located S u i ∧ Height.Eqv H (S.h.cut i) := by
  constructor
  · rintro rfl
    obtain ⟨i,m,l⟩ := (trace _ _).mp ((mem_ordinal _ _).mpr ⟨h,represented_ord _ _⟩)
    exact ⟨i,⟨m,l.symm⟩,ordinal_eq.mp l.symm⟩
  rintro ⟨i,⟨_,rfl⟩,k⟩
  exact ordinal_eq.mpr k.symm

theorem Address.names (s : Visible Γ S) (a : Address Γ S x) (h : Height.Visible Γ H) :
    Exist 1 Γ (fun w => x w=represented D (H w)) := by
  let R := fun w i => Obj.located (S w) (x w) i ∧ Height.codedPoint D.B
    (H w).carrier (H w).rel (S w).h.carrier (S w).h.rel i
  have p : Exist 1 Γ (fun w => ∃ i, R w i) := by
    refine sigR D.B.low.singles ?_
    intro Y Δ π m i d
    have v := (s.comp m).height
    exact (((a.comp m).located (s.comp m) d).toDef _ _).and
      (Height.codedPoint_def D.B (m.fam h.carrier) (m.fam h.rel) v.carrier v.rel d)
  exact p.congr fun w => Iff.trans (exists_congr fun i => and_congr_right fun k =>
    (Height.codedPoint_iff _ _ _).trans (and_iff_right k.1)) (names_iff _ (a.atStage w) _).symm

end
#print axioms Address.names
end GapStudy.ThreeSort.Local.Obj
