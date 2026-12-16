import ZThree.Grade

/-!
Uniform reading of normal forms in both situations. At the formal
top the number of alternating blocks is preserved. At a set cutoff
the whole formula becomes bounded in a larger window containing
that set.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space
variable {M : Model} {D : Basis M} [Adequate D] {W V : Scope D}
    {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {π : Y → X} {P Q : X → Prop} {r : ℕ} {b : Bool}
    {S T U : Space D} {μ : Obj D}

theorem Grade.read (p : Grade .all b r τ P) : Cost b r τ P := by
  induction r generalizing b X with
  | zero =>
    obtain ⟨_,q,t⟩ := base.mp p
    exact (q.fast.small.read _ _).congr fun x => (t x (Active.full _ _)).symm
  | succ r ih =>
    cases b with
    | false =>
      obtain ⟨R,q,t⟩ := sig.mp p
      refine (Cost.existsDef (P:=fun x y => R (x,y)) ((ih q).shift false)).congr ?_
      intro x
      exact (exists_congr fun _ => (and_iff_right trivial).symm).trans (t x (.full _ _)).symm
    | true =>
      obtain ⟨R,q,t⟩ := pi.mp p
      refine (Cost.existsDef (P:=fun x y => ¬R (x,y)) ((ih q).neg.shift false)).neg.congr ?_
      intro x
      rw [t x (.full _ _)]
      simp [Scope.has]

theorem Grade.restrict {l : Limit T} (p : Grade (.atLimit T l) b r τ P)
    (t : V.has (level T)) :
    ∃ Q, Plain V τ Q ∧ ∀ x, Active (.atLimit T l) τ x → (P x ↔ Q x) := by
  induction r generalizing b X with
  | zero =>
    obtain ⟨R,q,e⟩ := base.mp p
    have h : Within (.atLimit T l) V := fun _ a => Scope.down t ((mem_level _ _).mpr a)
    exact ⟨R,q.widen h,e⟩
  | succ r ih =>
    cases b with
    | false =>
      obtain ⟨R,q,e⟩ := sig.mp p
      obtain ⟨L,k,f⟩ := ih q
      refine ⟨_,Plain.some (R:=fun x y => L (x,y)) false (Mark.const t) k,?_⟩
      intro x a
      refine (e _ a).trans (exists_congr fun y => ?_)
      change (Inside T y ∧ R (x,y)) ↔ (mem y (level T) ∧ L (x,y))
      rw [mem_level]
      exact and_congr_right fun h => f _ (a.extra h)
    | true =>
      obtain ⟨R,q,e⟩ := pi.mp p
      obtain ⟨L,k,f⟩ := ih q
      refine ⟨_,Plain.each (R:=fun x y => L (x,y)) false (Mark.const t) k,?_⟩
      intro x a
      refine (e _ a).trans (forall_congr' fun y => ?_)
      change (Inside T y → R (x,y)) ↔ (mem y (level T) → L (x,y))
      rw [mem_level]
      exact imp_congr_right fun h => f _ (a.extra h)

omit [Adequate D] in
theorem Collects.congr {R L : Obj D → Obj D → Prop} {a : Obj D}
    (q : Collects W a R) (h : W.has a)
    (e : ∀ x y, W.has x → W.has y → (R x y ↔ L x y)) : Collects W a L := by
  obtain ⟨b,t,v⟩ := q
  refine ⟨b,t,?_⟩
  rintro x m ⟨y,l,p⟩
  have a := Scope.down h m
  obtain ⟨z,n,w⟩ := v x m ⟨y,l,(e _ _ a l).mpr p⟩
  exact ⟨z,n,(e _ _ a (Scope.down t n)).mp w⟩

omit [Adequate D] in
theorem Collects.congr_eq {R L : Obj D → Obj D → Prop} {a : Obj D}
    (q : Collects W a R) (h : ∀ x y, R x y ↔ L x y) : Collects W a L :=
  (show R=L from funext fun _ => funext fun _ => propext (h _ _)) ▸ q

end GapStudy.ThreeSort.Local.Obj

namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D]
    {T U V : Space D} {r : ℕ} {μ a : Obj D} {b : Bool} {R : Obj D → Obj D → Prop}

theorem CutOff.grade_collect (h : CutOff μ T U V) (m : Pool μ)
    (p : Grade (.atLimit T (h.limit m)) b r (TwoArgs D) (fun w => R w.1 w.2))
    (v : Inside T a) : Collects (.atLimit T (h.limit m)) a R := by
  have l : Inside V (level T) := level_lower (Height.Lt.trans h.lt h.rise)
  obtain ⟨Q,k,e⟩ := p.restrict (V:=.atLimit V h.high) l
  have d : Link (.atLimit V h.high) (fun x y => Q (x,y)) :=
    fun a b => k (.refl _) (Subst.two a b)
  exact (h.collect m d v).congr v fun _ _ u w => (e _ (.two u w)).symm

#print axioms Grade.read
#print axioms CutOff.grade_collect
end GapStudy.ThreeSort.Local.Obj
