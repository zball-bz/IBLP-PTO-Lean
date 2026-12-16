import ZThree.Fixed

/-! The internal immediate-predecessor relation on the natural
numbers. All recurrences on the natural numbers below use this
relation rather than an assumption of standardness.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {X : Type} {τ : Input D X} {f g : X → Obj D}
    {a x y z : Obj D} {i : M.N}

def Prev (x y : Obj D) := y=adj x x

theorem prev_zero (D : Basis M) [Adequate D] (x : Obj D) :
    ¬Prev x (natObj D D.B.zero) := fun h => nat_zero x (h.symm ▸ self_adj x)

theorem prev_next (D : Basis M) [Adequate D] (i : M.N) :
    Prev (natObj D i) (natObj D (D.B.succ i)) := (numeral_next _ _ _).mpr rfl

theorem prev_unique (m : Here x) (n : Here y) (u : Prev x z) (v : Prev y z) : x=y := by
  obtain ⟨i,rfl⟩ := (numbers _).mp m
  obtain ⟨j,rfl⟩ := (numbers _).mp n
  have e : natObj D (D.B.succ i) = natObj D (D.B.succ j) :=
    (prev_next _ _).trans (u.symm.trans (v.trans (prev_next _ _).symm))
  exact congrArg _ (D.B.ar.succ_inj (nat_inj D e))

theorem prev_mem (m : Prev x y) : mem x y := m.symm ▸ self_adj x

theorem prev_low : LocalRelation W (@Prev M D _) := by
  intro X τ f g h k V e Y υ π t
  have q := t.pull (h.widen e)
  exact q.adjoins q (t.pull (k.widen e))

theorem prev_well (n : Numerical W) : Well W (omegaObj D) Prev :=
  (well_mem n.omega).smaller fun _ _ _ _ => prev_mem

theorem prev_induction {P : Obj D → Prop} (n : Numerical W)
    (p : Slice W (omegaObj D) P) (l : P (natObj D D.B.zero))
    (s : ∀ i, P (natObj D i) → P (natObj D (D.B.succ i))) :
    ∀ i, P (natObj D i) := by
  refine fun i => (prev_well n).induct n.omega p ?_ _ (nat_mem _ i)
  intro x m ih
  obtain ⟨j,rfl⟩ := (numbers _).mp m
  rcases D.B.ar.pred j with rfl|⟨j,rfl⟩
  · exact l
  exact s _ (ih _ (nat_mem _ _) (prev_next _ _))

theorem row_first (h : W.has a) (m : W.has x) (e : HasRow a x) :
    ∃ y, before y a ∧ First (At a x) y := by
  obtain ⟨b,t,u⟩ := pred_exists h
  obtain ⟨c,_,w⟩ := ((Mark.const h).entry (Mark.const m) (Mark.id W)).sep t
  obtain ⟨z,r,l⟩ := e
  obtain ⟨y,p,q⟩ := least c ⟨_,(w _).mpr ⟨(u _).mpr r,l⟩⟩
  have v := (u _).mp ((w _).mp p).1
  exact ⟨_,v,((w _).mp p).2,fun _ a k => q _ a ((w _).mpr ⟨(u _).mpr (trans a v),k⟩)⟩

theorem first_row_def {h : X → Obj D} (a : Mark W τ f) (p : Mark W τ g) (q : Mark W τ h) :
    Plain W τ (fun w => First (At (f w) (g w)) (h w)) := by
  refine (Plain.entry a p q).and (Plain.forallPart true q ?_)
  intro Y υ π m z t
  exact (Plain.entry (m.pull a) (m.pull p) t).neg

#print axioms prev_induction
#print axioms row_first
end GapStudy.ThreeSort.Local.Obj
