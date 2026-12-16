import ZThree.LabDigits

/-! Arithmetic actions and tests transfer with arbitrary numerical
data arguments. In the countable-model reduction an independent
ground test can be recovered from any uniform forcing name for it.
-/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X J : Type} {τ : Input D X}
    {H : Gauge W K P G} {Q : X → Prop} {Λ : Arith.Context}
    {σ : X → J → M.N} {t : History.TrueArithmetic M}

theorem Ground.price [_root_.Countable M.R] [_root_.Countable M.F]
    (d : Ground H τ Q) : Delta W 1 τ Q := by
  have h := (d.name (.eq 0 0)).comp ((Subst.refl W τ).bind (Mark.const H.numbers.zero))
  obtain ⟨F,c,k⟩ := h H.force
  refine (Delta.exPart (R:=fun z p => F z p) H.rules false
    (Mark.const H.force.has) (fun _ m _ v => c.comp (m.bind v))).congr ?_
  intro z a
  constructor
  · rintro ⟨p,j,u⟩
    obtain ⟨v,l⟩ := H.force.filter j
    exact ((k _ a).2 v).mp ⟨_,l,u⟩
  intro e
  obtain ⟨v,_⟩ := H.force.filter H.force.empty
  obtain ⟨p,l,u⟩ := ((k _ a).2 v).mpr e
  exact ⟨p,v.legal l,u⟩

theorem expr (t : History.TrueArithmetic M) (p : Arith.Expr J)
    (k : ∀ j, Numeric H τ (fun z => σ z j)) :
    Ground H τ (fun z => p.eval (Arith.model D.B.ar.raw t) (σ z)) := by
  induction p generalizing X with
  | eq i j => exact Numeric.eq (k i) (k j)
  | rel n i j => exact Numeric.rel (k i) (k j) n
  | neg _ ih => exact (ih k).neg
  | and _ _ ih jh => exact (ih k).and (jh k)
  | ex φ ih =>
    refine Statement.existsNum (Q:=fun _ _ _ z i =>
      φ.eval (Arith.model D.B.ar.raw t) (Arith.adjoin (σ z) i)) ?_
    refine ih (σ:=fun (w : X × Obj D) => Arith.adjoin (σ w.1) (digit w.2)) ?_
    rintro (_|i)
    · exact (Datum.snd _ _).digit
    exact (k _).fst

theorem numeric_test {P' : Arith.Pred Λ} (d : Arith.Def Λ P')
    {u : X → Λ.args (Arith.model D.B.ar.raw t)}
    (k : ∀ j, Numeric H τ (fun z => Λ.read (Arith.model D.B.ar.raw t) (u z) j)) :
    Ground H τ (fun z => P' (Arith.model D.B.ar.raw t) (u z)) := by
  obtain ⟨φ,h⟩ := d
  exact Ground.cast (expr t φ k) fun _ _ => h _ _

theorem numeric_term [_root_.Countable M.R] [_root_.Countable M.F]
    {a : Arith.Value Λ} (d : Arith.Term Λ a)
    {u : X → Λ.args (Arith.model D.B.ar.raw t)}
    (k : ∀ j, Numeric H τ (fun z => Λ.read (Arith.model D.B.ar.raw t) (u z) j)) :
    Numeric H τ (fun z => a (Arith.model D.B.ar.raw t) (u z)) := by
  refine ⟨fun _ _ => Scope.down H.numbers.omega (nat_mem _ _),
    fun _ h _ _ => (inside_ordinal.mpr h).down (nat_mem _ _),?_,?_⟩
  · have h : Ground H (extra τ) (fun z =>
        a (Arith.model D.B.ar.raw t) (u z.1)=digit z.2) := by
      refine numeric_test (t:=t) (d (.fst Λ) (.snd Λ))
        (u:=fun (z : X × Obj D) => (u z.1,digit z.2)) ?_
      rintro (_|i)
      · exact (Datum.snd _ _).digit
      exact (k _).fst
    refine Ground.price (Ground.cast (((Datum.snd H τ).here).and h) ?_)
    intro z _
    exact ⟨fun ⟨e,l⟩ => (congrArg (natObj D) l).trans (digit_eq e),
      fun l => ⟨l ▸ nat_mem _ _,by rw [←l,digit_num]⟩⟩
  intro Γ ρ m
  exact Engine.term (t:=t) d (v:=u ∘ ρ) fun i => (k i).read m

#print axioms numeric_test
#print axioms numeric_term
end GapStudy.ThreeSort.Local.Obj.Lab
