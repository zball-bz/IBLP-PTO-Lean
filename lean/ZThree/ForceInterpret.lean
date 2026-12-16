import ZThree.ForceNumbers

/-! Relativization of all uniform arithmetic formulas and terms
to the fixed forcing language. This is a structural translation,
not an additional predicate for arithmetic truth. -/
namespace GapStudy.ThreeSort.Local.Obj.Engine
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {Γ : Context W K P G} {X : Type}
    {Λ : Arith.Context} {t : History.TrueArithmetic M}
    {σ : Γ.domain → X → M.N}

theorem expr (t : History.TrueArithmetic M) (φ : Arith.Expr X)
    (d : ∀ i, Term Γ (fun u => natObj D (σ u i))) :
    Static Γ (fun u => φ.eval (Arith.model D.B.ar.raw t) (σ u)) := by
  induction φ generalizing Γ with
  | eq i j => exact Static.congr ((d i).eq (d j)) fun _ => (nat_inj D).eq_iff
  | rel n i j => exact (d i).numeric (d j) n
  | neg _ ih => exact (ih d).neg
  | and _ _ ih jh => exact (ih d).and (jh d)
  | ex φ ih =>
    refine Static.exNumbers (Q:=fun u i => φ.eval (Arith.model D.B.ar.raw t)
      (Arith.adjoin (σ u) i)) ?_
    intro Δ π m y k
    refine ih (σ:=fun v => Arith.adjoin (σ (π v)) (y v)) ?_
    rintro (_|i)
    · exact k.term
    exact (d i).comp m

theorem interpret {Q : Arith.Pred Λ} (p : Arith.Def Λ Q)
    {v : Γ.domain → Λ.args (Arith.model D.B.ar.raw t)}
    (d : ∀ i, Term Γ (fun u => natObj D (Λ.read (Arith.model D.B.ar.raw t) (v u) i))) :
    Static Γ (fun u => Q (Arith.model D.B.ar.raw t) (v u)) := by
  obtain ⟨φ,h⟩ := p
  exact Static.congr (expr t φ d) fun _ => h _ _

theorem term {x : Arith.Value Λ} (p : Arith.Term Λ x)
    {v : Γ.domain → Λ.args (Arith.model D.B.ar.raw t)}
    (d : ∀ i, Term Γ (fun u => natObj D (Λ.read (Arith.model D.B.ar.raw t) (v u) i))) :
    Term Γ (fun u => natObj D (x (Arith.model D.B.ar.raw t) (v u))) := by
  refine ⟨fun u => (Γ.site u).numeral _,?_⟩
  intro Δ π m y k
  refine Static.congr (Static.exNumbers (Q:=fun z i =>
    natObj D i=y z ∧ x (Arith.model D.B.ar.raw t) (v (π z))=i) ?_) ?_
  · intro Θ ρ l i h
    refine (h.eq (l.mark k)).and (interpret (t:=t) (p (.fst Λ) (.snd Λ))
      (v:=fun z => (v (π (ρ z)),i z)) ?_)
    rintro (_|j)
    · exact h.term
    exact (d j).comp (m.trans l)
  exact fun _ => ⟨fun ⟨_,a,b⟩ => (congrArg (natObj D) b).trans a,fun e => ⟨_,e,rfl⟩⟩

theorem relation {F : Arith.Relation} (p : Arith.DefRelation F)
    (t : History.TrueArithmetic M) {i j : Γ.domain → M.N}
    (a : Term Γ (fun u => natObj D (i u))) (b : Term Γ (fun u => natObj D (j u))) :
    Static Γ (fun u => F (Arith.model D.B.ar.raw t) (i u) (j u)) := by
  open Arith in
    refine interpret (t:=t) (p ((Carries.fst _).mark (Arith.Mark.snd Arith.empty)).term
      (Arith.Mark.snd (up Arith.empty)).term) (v:=fun u => (((),i u),j u)) ?_
  rintro (_|(_|k))
  · exact b
  · exact a
  exact nomatch k

#print axioms interpret
#print axioms term
#print axioms relation
end GapStudy.ThreeSort.Local.Obj.Engine
