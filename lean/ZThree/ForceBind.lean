import ZThree.ForceConstruct

/-! Quantification over the current level. Ground statements permit
ordinary witnesses. Universal quantification of names also has an
ordinary reading, by regularity. The existential clause for varying
formulas retains the density quantifier. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {R : Γ.domain → Obj D → Obj D → Prop} {Q : Γ.domain → Obj D → Prop}

def Context.plus (Γ : Context W K P G) : Context W K P G where
  domain := {v : Γ.domain × Obj D // Inside (Γ.site v.1).stage v.2}
  keys := Option Γ.keys
  site v := Γ.site v.val.1
  read v := Arith.adjoin (Γ.read v.val.1) v.val.2
  inside v i := by cases i with
    | none => exact v.property
    | some => exact Γ.inside _ _

theorem Pull.fst (Γ : Context W K P G) : Pull Γ.plus Γ (fun v => v.val.1) :=
  ⟨fun _ => rfl,fun i => ⟨some i,fun _ => rfl⟩⟩

theorem Mark.snd (Γ : Context W K P G) : Mark Γ.plus (fun v => v.val.2) :=
  ⟨none,fun _ => rfl⟩

theorem ex (r : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
    ∀ y, Mark Δ y → Represents Δ (fun z => R (π z) (y z))) :
    Represents Γ (fun z p => Positive P
      (fun q => ∃ y, Inside (Γ.site z).stage y ∧ R z y q) p) := by
  obtain ⟨φ,h⟩ := r _ (Pull.fst Γ) _ (Mark.snd Γ)
  refine ⟨.ex φ,?_⟩
  intro z p v
  unfold Focus.read
  simp only [Pattern.eval]
  constructor
  · intro t q l e
    obtain ⟨a,j,d,y,m,n⟩ := t _ l e
    have w := (mem_level _ _).mp m
    exact ⟨a,j,d,y,w,(h ⟨(z,y),w⟩ _ ((Γ.site z).keeps v ⟨j,e.trans d⟩)).mp n⟩
  intro t q l e
  obtain ⟨a,j,d,y,m,n⟩ := t _ l e
  exact ⟨a,j,d,y,(mem_level _ _).mpr m,(h ⟨(z,y),m⟩ _ ((Γ.site z).keeps v ⟨j,e.trans d⟩)).mpr n⟩

theorem all (r : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
    ∀ y, Mark Δ y → Represents Δ (fun z => R (π z) (y z))) :
    Represents Γ (fun z p => ∀ y, Inside (Γ.site z).stage y → R z y p) := by
  refine (ex (R:=fun z y => Deny P (R z y)) (fun _ m _ a => (r _ m _ a).deny)).deny.congr ?_
  intro z p v
  have t := r _ (Pull.fst Γ) _ (Mark.snd Γ)
  constructor
  · intro l y m
    refine (t.dense ⟨(z,y),m⟩ v).mp ?_
    intro q a b
    refine not_not.mp fun n => l ⟨q,a,b,?_⟩
    exact fun w e f => ⟨w,e,.refl _,y,m,Deny.keep _ _ _ a n _ ⟨e,f⟩⟩
  rintro l ⟨q,a,b,h⟩
  obtain ⟨w,e,f,y,m,n⟩ := h q a (.refl _)
  exact n ⟨w,e,.refl _,t.keep ⟨(z,y),m⟩ v ⟨e,b.trans f⟩ (l _ m)⟩

theorem Static.ex (r : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
    ∀ y, Mark Δ y → Static Δ (fun z => Q (π z) (y z))) :
    Static Γ (fun z => ∃ y, Inside (Γ.site z).stage y ∧ Q z y) :=
  Represents.congr (Engine.ex (R:=fun z y _ => Q z y) r) fun _ _ v =>
    ⟨(const_regular _ _).closed _ v.1,fun h q a _ => ⟨q,a,.refl _,h⟩⟩

theorem Static.all (r : ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
    ∀ y, Mark Δ y → Static Δ (fun z => Q (π z) (y z))) :
    Static Γ (fun z => ∀ y, Inside (Γ.site z).stage y → Q z y) :=
  Engine.all (R:=fun z y _ => Q z y) r

#print axioms all
#print axioms Static.ex
end GapStudy.ThreeSort.Local.Obj.Engine
