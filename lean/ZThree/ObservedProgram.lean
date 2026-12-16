import ZThree.ObservedBind

/-! Uniform ordinary equations are realized by one query in
every generic reading. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b i x y : Obj D} {v : Generic W K P}
    {φ ψ : Query}

abbrev Effect (W : Scope D) (K : Space D) (P : Obj D) :=
  Generic W K P → Query → Obj D → Obj D → Obj D → Prop

abbrev Test (W : Scope D) (K : Space D) (P : Obj D) :=
  Generic W K P → Query → Obj D → Obj D → Obj D → Obj D → Prop

def Implements (G : Obj D) (φ : Query) (Q : Effect W K P) :=
  ∀ (v : Generic W K P) ⦃b i x⦄, W.has b → v.position b → Here i → before x b →
    (v.marking (G:=G) φ b i x ↔ Q v φ b i x)

def Tests (G : Obj D) (ψ : Query) (R : Test W K P) :=
  ∀ (v : Generic W K P) (φ : Query) ⦃b i x y⦄, W.has b → v.position b → Here i →
    before x b → before y b →
    (v.verifies G φ ψ b i x y ↔ v.marking (G:=G) φ b i y ∧ R v φ b i x y)

theorem implement {Q : Effect W K P} (H : Gauge W K P G)
    (d : ∀ {Γ : Context W K P G} (s : Γ.domain → Frame W K P G),
      Indexed Γ s → Mark Γ (fun z => (s z).slot) → ∀ x, Mark Γ x →
        Observed Γ (fun v z => Q v (s z).stamp (ordinal (s z).stage) (s z).slot (x z))) :
    ∃ φ, Implements G φ Q := by
  obtain ⟨θ,q⟩ := d (Γ:=task W K P G) Task.s (fun _ => rfl)
    ⟨(0 : Fin 2),fun _ => rfl⟩ Task.x ⟨(1 : Fin 2),fun _ => rfl⟩
  refine ⟨θ.compile Fin.val 2,?_⟩
  intro v b i x h a l t
  obtain ⟨A,rfl,k,w⟩ := a.stage
  obtain ⟨s,rfl,rfl,e⟩ := Frame.obtain_frame H h k w l (θ.compile Fin.val 2)
  have m := (before_ordinal _ _).mp t
  rw [←e]
  specialize q ⟨s,x,m⟩ s rfl v a
  refine Iff.trans ?_ q
  constructor
  · rintro ⟨p,r,d⟩
    have f := (s.runs.mp d).2.2
    rw [e] at f
    exact ⟨p,r,(θ.compile_eval _ _ _ Fin.val 2 (fun j => j.isLt) _ _).mp f⟩
  rintro ⟨p,r,d⟩
  obtain ⟨q,u,g⟩ := a
  obtain ⟨z,j,n,c⟩ := v.extend r u
  refine ⟨z,j,s.runs.mpr ⟨m,⟨n.1,position_keep _ _ _ _ _ (v.legal u) g _ c⟩,?_⟩⟩
  rw [e]
  exact (θ.compile_eval _ _ _ Fin.val 2 (fun j => j.isLt) _ _).mpr
    ((s.canonical ((task W K P G).read ⟨s,x,m⟩) θ).keep _ (v.legal r) d _ n)

#print axioms implement

theorem test {R : Test W K P} (H : Gauge W K P G)
    (d : ∀ {Γ : Context W K P G} (s : Γ.domain → Frame W K P G),
      Indexed Γ s → Mark Γ (fun z => (s z).slot) → ∀ x y, Mark Γ x → Mark Γ y →
        Observed Γ (fun v z => R v (s z).stamp (ordinal (s z).stage) (s z).slot (x z) (y z))) :
    ∃ ψ, Tests G ψ R := by
  obtain ⟨θ,q⟩ := d (Γ:=offer W K P G) (fun z => z.s) (fun _ => rfl)
    ⟨(0 : Fin 3),fun _ => rfl⟩ (fun z => z.x) Offer.y ⟨(1 : Fin 3),fun _ => rfl⟩
      ⟨(2 : Fin 3),fun _ => rfl⟩
  refine ⟨θ.compile Fin.val 3,?_⟩
  intro v φ b i x y h a l t m
  obtain ⟨A,rfl,k,w⟩ := a.stage
  obtain ⟨s,rfl,rfl,rfl⟩ := Frame.obtain_frame H h k w l φ
  let z : Offer W K P G := ⟨⟨s,x,(before_ordinal _ _).mp t⟩,y,(before_ordinal _ _).mp m⟩
  have d (p) : Ask W K P G s.stamp (θ.compile Fin.val 3) (ordinal s.stage) s.slot x y p ↔
      s.read ((offer W K P G).read z) p θ :=
    s.asks.trans (θ.compile_eval _ _ _ Fin.val 3 (fun j => j.isLt) _ _)
  have g := gamma_regular H s.stamp h s.slot y
  have r := s.canonical ((offer W K P G).read z) θ
  refine Iff.trans ?_ ((v.conj g.keep r.keep).trans
    (and_congr Iff.rfl (q z s rfl v a)))
  exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (d _))

#print axioms test
end GapStudy.ThreeSort.Local.Obj.Engine
