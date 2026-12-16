import ZThree.LowSupply

/-! Uniform iterations of the first high-position operation over
a supplied two-dimensional clock. The same comparison test will
also be used to take the first high bound on the entire graph. -/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {I g h d i k y : Obj D} {r : ℕ} {b : Bool}
    {X : Type} {τ : Input D X} {a f l v : X → Obj D}

namespace HighStep

def Region (b : Bool) (j i : Obj D) := if b then True else Earlier j i

def Fits (W : Scope D) (K : Space D) (I : Obj D) (b : Bool) (d g i y : Obj D) :=
  High W K y ∧ before d y ∧
    ∀ j, mem j I → Region b j i → ∀ z, before z g → At g j z → before z y

def Step (W : Scope D) (K : Space D) (I : Obj D) (b : Bool) (d g i y : Obj D) :=
  First (Fits W K I b d g i) y

theorem region_low (W : Scope D) (b : Bool) : LocalRelation W (Region b) := by
  intro X τ j i p q
  cases b
  · exact Obj.earlier_test W p q
  exact (Plain.eq p p).congr fun _ => by simp [Region]

theorem fits_delta (p : Prepared W (r+1) K) (u : W.has I) (b : Bool)
    (m : Mark W τ a) (n : Mark W τ f) (s : Mark W τ l) (t : Mark W τ v) :
    Delta W 1 τ (fun z => Fits W K I b (a z) (f z) (l z) (v z)) := by
  have h : Plain W τ (fun z => ∀ j, mem j I → Region b j (l z) →
      ∀ w, before w (f z) → At (f z) j w → before w (v z)) := by
    refine Plain.forallPart false (Mark.const u) ?_
    intro Y υ π e j h
    refine (region_low W b h (e.pull s)).imp (Plain.forallPart true (e.pull n) ?_)
    intro Z ξ ρ q k c
    let g := e.trans q
    exact (Plain.entry (g.pull n) (q.pull h) c).imp (Plain.before c (g.pull t))
  exact (high_delta p t).and (p.schemas.rules _ (by omega)) (((Plain.before m t).and h).delta _)

theorem delta (p : Prepared W (r+1) K) (u : W.has I) (b : Bool)
    (m : Mark W τ a) (n : Mark W τ f) (s : Mark W τ l) (t : Mark W τ v) :
    Delta W 1 τ (fun z => Step W K I b (a z) (f z) (l z) (v z)) := by
  intro c
  have k := p.schemas.rules 1 (by omega)
  refine k.both (fits_delta p u b m n s t c) (k.forallPart true t ?_)
  intro Y υ π e j h
  exact (fits_delta p u b (e.pull m) (e.pull n) (e.pull s) h).neg c

theorem congr (e : ∀ j, mem j I → Region b j i → ∀ z, At g j z ↔ At h j z) :
    Step W K I b d g i y ↔ Step W K I b d h i y := by
  have l : Fits W K I b d g i=Fits W K I b d h i := by
    refine funext fun x => propext (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor
    · intro p j u v z _ w
      have t := (e _ u v _).mpr w
      exact p _ u v _ t.bounds.2 t
    intro p j u v z _ w
    have t := (e _ u v _).mp w
    exact p _ u v _ t.bounds.2 t
  unfold Step
  rw [l]

theorem exists_step (p : Prepared W (r+1) K) (u : W.has I) (b : Bool)
    (m : W.has d) (n : W.has g) (s : W.has i) : ∃ y, W.has y ∧ Step W K I b d g i y := by
  obtain ⟨T,h,l,c⟩ := high_cover p (Scope.dbl m n)
  obtain ⟨e,k⟩ := c.double ((dbl_eq _ _ _).mpr rfl)
  have f : Fits W K I b d g i (ordinal T) :=
    ⟨l,(before_ordinal _ _).mpr e,fun _ _ _ _ v _ => (before_ordinal _ _).mpr (k.before v)⟩
  exact grade_first_in (p.schemas.rules 1 (by omega))
    (fits_delta p u b (Mark.const m) (Mark.const n) (Mark.const s) (Mark.id W) false)
    ⟨_,h,f⟩

theorem equations (p : Prepared W (r+1) K) (u : W.has I) (l : Well W I Earlier)
    (m : W.has d) : Equations W I Earlier (Step W K I false d) := by
  refine ⟨u,Obj.earlier_test W,l,
    fun _ _ _ _ _ h i y => delta p u false (Mark.const m) h i y false,
    fun _ _ _ _ _ _ _ _ e => congr e,
    fun _ _ _ _ _ _ _ _ h k => First.unique h k,?_⟩
  exact fun _ _ n _ h _ => exists_step p u false m n (Scope.down u h)

end HighStep
#print axioms HighStep.equations
end GapStudy.ThreeSort.Local.Obj
