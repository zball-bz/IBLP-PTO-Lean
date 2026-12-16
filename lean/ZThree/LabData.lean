import ZThree.LabLanguage

/-! Explicit data terms and substitution. A term has a total
ground graph at cost Delta-one. It is computed inside any
eligible stage containing its arguments. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G : Obj D} {X Y Z : Type} {τ : Input D X} {υ : Input D Y}
    {Γ Δ : Engine.Context W K P G} {π : Y → X} {ρ : Γ.domain → X}
    {H : Gauge W K P G} {x y : X → Obj D}

structure Datum (H : Gauge W K P G) (τ : Input D X) (x : X → Obj D) : Prop where
  owned : ∀ z, Active W τ z → W.has (x z)
  bound : ∀ {S : Space D}, Limit S → counts D < S → ∀ z, WithinSet (level S) τ z → Inside S (x z)
  graph : Delta W 1 (extra τ) (fun z => x z.1=z.2)
  read : ∀ {Γ : Engine.Context W K P G} {ρ : Γ.domain → X}, Readable Γ τ ρ →
    Engine.Term Γ (x ∘ ρ)

namespace Datum

theorem var (h : x ∈ τ) : Datum H τ x :=
  ⟨fun _ v => v _ h,fun _ _ _ m => (mem_level _ _).mp (m _ h),
    (Plain.eq (Mark.fst (.inl h)) (Mark.snd _ _)).delta _,fun m => m _ h⟩

theorem snd (H : Gauge W K P G) (τ : Input D X) :
    Datum H (extra τ) (fun z => z.2) := var (.inl rfl)

theorem omega : Datum H τ (fun _ => omegaObj D) :=
  ⟨fun _ _ => H.numbers.omega,fun _ l _ _ => inside_ordinal.mpr l,
    (Plain.eq (Mark.const H.numbers.omega) (Mark.snd _ _)).delta _,fun _ => Engine.Term.omega⟩

theorem tag (n : ℕ) : Datum H τ (fun _ => Terms.tag D n) :=
  ⟨fun _ _ => Scope.down H.numbers.omega (Terms.tag_mem _ _),
    fun _ h _ _ => (inside_ordinal.mpr h).down (Terms.tag_mem _ _),
    (Plain.eq (Mark.const (Scope.down H.numbers.omega (Terms.tag_mem D n)))
      (Mark.snd _ _)).delta _,fun _ => Engine.Term.tag n⟩

theorem top : Datum H τ (fun _ => Lab.top D) := tag 0

theorem comp (d : Datum H τ x) (r : Route υ τ π) : Datum H υ (x ∘ π) :=
  ⟨fun _ v => d.owned _ ((r.subst W).active v),
    fun l h _ v => d.bound l h _ fun _ t => v _ (r t),
    d.graph.comp (r.subst W).up,fun m => d.read (ρ:=π ∘ _) fun _ t => m _ (r t)⟩

theorem fst (d : Datum H τ x) : Datum H (extra τ) (fun w => x w.1) :=
  d.comp (Route.fst τ)

theorem price {R : X → Obj D → Prop} (d : Datum H τ x)
    (h : Delta W 1 (extra τ) (fun z => R z.1 z.2)) :
    Delta W 1 τ (fun z => R z (x z)) := by
  rintro (_|_)
  · have k : Grade W false 1 τ (fun z => ∃ a, W.has a ∧ x z=a ∧ R z a) := by
      refine oneEx ?_
      intro Y υ π m y t
      exact H.rules.both ((d.graph false).comp (m.bind t)) ((h false).comp (m.bind t))
    exact k.congr fun _ a => ⟨fun ⟨_,_,rfl,e⟩ => e,fun e => ⟨_,d.owned _ a,rfl,e⟩⟩
  have k : Grade W true 1 τ (fun z => ∀ a, W.has a → x z=a → R z a) := by
    refine oneAll ?_
    intro Y υ π m y t
    exact ((d.graph.comp (m.bind t)).imp H.rules (h.comp (m.bind t))) true
  exact k.congr fun _ a => ⟨fun e => e _ (d.owned _ a) rfl,fun e _ _ m => m ▸ e⟩

theorem name {Q : Generic W K P → X → Obj D → Prop} (d : Datum H τ x)
    (r : Named (extra τ) (fun v z => Q v z.1 z.2)) :
    Named τ (fun v z => Q v z (x z)) := by
  intro p
  obtain ⟨F,c,k⟩ := r p
  refine ⟨fun z => F (z,x z),?_,fun z a => k _ (a.extra (d.owned _ a))⟩
  have b := Subst.fst W (extra τ)
  have e := (Subst.fst W τ).trans b
  exact d.fst.price (R:=fun (z : X × Obj D) y => F (z.1,y) z.2) (c.comp
    ((e.bind (Mark.snd _ _)).bind (b.pull (Mark.snd _ _))))

end Datum
#print axioms Datum.price
#print axioms Datum.name
end GapStudy.ThreeSort.Local.Obj.Lab
