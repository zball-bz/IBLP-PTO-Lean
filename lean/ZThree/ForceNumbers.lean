import ZThree.ForceSets

/-! The numerical quantifiers of a query range over precisely the
numbers of the original three-sort structure, including nonstandard
ones. Tags use constant programs, already covered by the fixed
arithmetic signature. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space OneY.PairPTO.ACA
open Clock (Arithmetic)
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D}
    {Γ Δ : Context W K P G} {π : Δ.domain → Γ.domain}
    {x y : Γ.domain → Obj D} {i j : Γ.domain → M.N}
    {R : Γ.domain → M.N → Obj D → Prop} {Q : Γ.domain → M.N → Prop}

theorem Term.arithmetic (t : Term Γ x) (a : Term Γ y) (n : ℕ) :
    Static Γ (fun u => Arithmetic n (x u) (y u)) := t.signal (n+4) a

theorem Term.numeric (t : Term Γ (fun u => natObj D (i u)))
    (a : Term Γ (fun u => natObj D (j u))) (n : ℕ) :
    Static Γ (fun u => M.pred n (i u) (j u)) := by
  refine Static.congr (t.arithmetic a n) ?_
  intro u
  constructor
  · rintro ⟨s,k,e,f,h⟩
    rwa [←nat_inj D e,←nat_inj D f]
  exact fun h => ⟨_,_,rfl,rfl,h⟩

theorem Term.tag (n : ℕ) : Term Γ (fun _ => Terms.tag D n) := by
  refine ⟨fun u => (Γ.site u).numeral _,?_⟩
  intro Δ π m z k
  refine Static.congr (k.term.arithmetic k.term (Raw.runIndex (.const n))) ?_
  intro u
  unfold Arithmetic Terms.tag
  rw [OmegaY.PTO.Sentence.graph_const D.B.ar.raw n]
  exact ⟨fun ⟨_,_,_,e,h⟩ => (congrArg (natObj D) h).trans e,
    fun h => ⟨_,_,h,h,rfl⟩⟩

theorem Term.here (t : Term Γ x) : Static Γ (fun u => Here (x u)) := by
  refine Static.congr (t.arithmetic (tag 0) (Raw.runIndex (.const 0))) ?_
  intro u
  unfold Arithmetic
  rw [OmegaY.PTO.Sentence.graph_const D.B.ar.raw 0,Here,numbers]
  exact ⟨fun ⟨i,_,e,_,_⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,_,e,rfl,rfl⟩⟩

theorem Term.omega : Term Γ (fun _ => omegaObj D) :=
  build (fun u => (Γ.site u).omega) fun _ _ _ t => t.term.here

theorem allNumbers (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ i : Δ.domain → M.N, Mark Δ (fun v => natObj D (i v)) →
        Represents Δ (fun z => R (π z) (i z))) :
    Represents Γ (fun u p => ∀ i, R u i p) := by
  have b := Term.forallMem (Γ:=Γ)
    (R:=fun u y p => ∀ i, natObj D i=y → R u i p) Term.omega
  refine (b ?_).congr ?_
  · intro Δ π m y t a
    choose i e using fun v => (numbers _).mp (a v)
    have k : Mark Δ (fun v => natObj D (i v)) := (funext e).symm ▸ t
    refine (h _ m i k).congr ?_
    intro u p _
    exact ⟨fun q j f => (nat_inj D ((e _).trans f.symm)) ▸ q,fun q => q _ (e _)⟩
  exact fun _ _ _ => ⟨fun q i => q _ (nat_mem _ i) _ rfl,fun q _ _ i _ => q i⟩

theorem Static.allNumbers (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ i : Δ.domain → M.N, Mark Δ (fun v => natObj D (i v)) →
        Static Δ (fun z => Q (π z) (i z))) :
    Static Γ (fun u => ∀ i, Q u i) :=
  Engine.allNumbers (R:=fun u i _ => Q u i) h

theorem Static.exNumbers (h :
    ∀ {Δ : Context W K P G} (π : Δ.domain → Γ.domain), Pull Δ Γ π →
      ∀ i : Δ.domain → M.N, Mark Δ (fun v => natObj D (i v)) →
        Static Δ (fun z => Q (π z) (i z))) :
    Static Γ (fun u => ∃ i, Q u i) :=
  Static.congr (Static.allNumbers (Q:=fun u i => ¬Q u i)
    fun _ m _ t => (h _ m _ t).neg).neg fun _ => by simp

#print axioms Term.omega
#print axioms Static.exNumbers
end GapStudy.ThreeSort.Local.Obj.Engine
