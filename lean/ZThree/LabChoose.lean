import ZThree.LabRigid

/-! Total selection from a bounded singleton, with ground zero
on a malformed or ambiguous input. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}

variable {F : X → Obj D → Prop} {L : Obj D → Prop} {u w : Obj D}

theorem Rigid.exPart (c : Bool) (p : Datum H τ x)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Rigid H υ (fun z => F (π z) (y z))) :
    Rigid H τ (fun z => ∃ y, Part c y (x z) ∧ F z y) :=
  Rigid.some c p (h _ (Route.fst _) _ (Datum.snd _ _))

theorem Rigid.allPart (c : Bool) (p : Datum H τ x)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Rigid H υ (fun z => F (π z) (y z))) :
    Rigid H τ (fun z => ∀ y, Part c y (x z) → F z y) :=
  Rigid.all c p (h _ (Route.fst _) _ (Datum.snd _ _))

theorem Datum.from_graph (e : ∀ z, Active W τ z → W.has (x z))
    (b : ∀ {S : Space D}, Limit S → counts D < S → ∀ z, WithinSet (level S) τ z →
      Inside S (x z))
    (f : Rigid H (extra τ) (fun z => x z.1=z.2)) : Datum H τ x := by
  refine ⟨e,b,f.price,?_⟩
  intro Γ ρ m
  refine ⟨fun z => b (Γ.site z).limit (Γ.site z).higher _ fun i t =>
    (mem_level _ _).mpr ((m i t).inside z),?_⟩
  intro Δ π n y k
  exact f.read ((m.comp n).bind k.term)

def OnlyHere (u : Obj D) (L : Obj D → Prop) (w : Obj D) :=
  before w u ∧ L w ∧ ∀ y, before y u → L y → y=w

noncomputable def pick (u : Obj D) (L : Obj D → Prop) := by
  classical
  exact if h : ∃ w, OnlyHere u L w then h.choose else top D

theorem picked (h : OnlyHere u L w) : pick u L=w := by
  classical
  have p : ∃ v, OnlyHere u L v := ⟨_,h⟩
  rw [pick,dif_pos p]
  exact h.2.2 _ p.choose_spec.1 p.choose_spec.2.1

theorem pick_iff :
    pick u L=w ↔ OnlyHere u L w ∨
      (¬∃ y, before y u ∧ OnlyHere u L y) ∧ top D=w := by
  constructor
  · rintro rfl
    by_cases h : ∃ y, OnlyHere u L y
    · obtain ⟨y,m⟩ := h
      exact .inl (by rw [picked m];exact m)
    classical
    exact .inr ⟨fun ⟨_,_,m⟩ => h ⟨_,m⟩,by rw [pick,dif_neg h]⟩
  rintro (q|⟨h,rfl⟩)
  · exact picked q
  have e : ¬∃ y, OnlyHere u L y := fun ⟨_,m⟩ => h ⟨_,m.1,m⟩
  classical
  rw [pick,dif_neg e]

theorem picked_bound (u : Obj D) (L : Obj D → Prop) : before (pick u L) u ∨ top D=pick u L :=
  (pick_iff.mp rfl).imp And.left And.right

#print axioms Datum.from_graph

theorem Datum.choose (p : Datum H τ x)
    (h : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Rigid H υ (fun z => F (π z) (y z))) :
    Datum H τ (fun z => pick (x z) (F z)) := by
  have c : ∀ {Y : Type} {υ : Input D Y} (π : Y → X), Route υ τ π →
      ∀ y, Datum H υ y → Rigid H υ (fun z => OnlyHere (x (π z)) (F (π z)) (y z)) := by
    intro Y υ π m y t
    refine (Rigid.before t (p.comp m)).and ((h _ m _ t).and
      (Rigid.allPart true (p.comp m) ?_))
    intro Z κ ρ n w q
    exact (h _ (m.trans n) _ q).imp (Rigid.eq q (t.comp n))
  refine Datum.from_graph ?_ ?_ ?_
  · intro z a
    exact (picked_bound _ _).elim (Scope.lower (p.owned _ a))
      (fun e => e ▸ H.numbers.zero)
  · intro S l w z b
    exact (picked_bound _ _).elim (p.bound l w z b).before
      (fun e => e ▸ (inside_ordinal.mpr w).down (nat_mem _ _))
  have s := Datum.snd H τ
  have r := c _ (Route.fst τ) _ s
  have d := Rigid.exPart (F:=fun z y => OnlyHere (x z) (F z) y) true p c
  exact (r.or (d.neg.fst.and (Rigid.eq Datum.top s))).congr fun _ => pick_iff.symm

#print axioms Datum.choose
end GapStudy.ThreeSort.Local.Obj.Lab
