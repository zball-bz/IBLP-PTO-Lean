import YNext.MultiRead

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}


variable {α β : Y→Key B} {γ ε : Y→Price B m}

theorem ReadKey.fixed (a : Key B) : ReadKey B Γ (fun _ => a) := fun _ => Eval.constAxis _

theorem eqKey (p : ReadKey B Γ α) (q : ReadKey B Γ β) :
    Def B.H Γ (fun y => α y=β y) := by
  have h : Def B.H Γ (fun y => ∀ i, ofLex (α y) i=ofLex (β y) i) :=
    Def.finite B.H (fun i => Eval.axis_eq (p i) (q i))
  exact h.congr fun _ => ⟨fun f => ofLex.injective (funext f),by intro e;rw [e];simp⟩

theorem ltKey (p : ReadKey B Γ α) (q : ReadKey B Γ β) :
    Def B.H Γ (fun y => α y<β y) := by
  have h : Def B.H Γ (fun y => ∃ i, (∀ j, j< i → ofLex (α y) j=ofLex (β y) j) ∧
      ofLex (α y) i<ofLex (β y) i) := Def.any B.H (fun i =>
    (Def.finite B.H (p:=fun j y => j< i → ofLex (α y) j=ofLex (β y) j)
      (fun j => (Def.constProp B.H _).imp (Eval.axis_eq (p j) (q j)))).and
        (Eval.axis_lt (p i) (q i)))
  exact h

theorem neKey (p : ReadKey B Γ α) (q : ReadKey B Γ β) :
    Def B.H Γ (fun y => α y≠β y) := (eqKey p q).neg
theorem leKey (p : ReadKey B Γ α) (q : ReadKey B Γ β) :
    Def B.H Γ (fun y => α y≤β y) := (ltKey q p).neg.congr fun _ => not_lt

theorem view_Allows (p : Place B Γ a) (q : ReadKey B Γ α) :
    Def B.H Γ (fun y => Allows (a y) (α y)) := by
  have h : Def B.H Γ (fun y => ∀ i j, i≤j → ofLex (α y) i≤ofLex (α y) j) :=
    Def.finite B.H (fun i => Def.finite B.H (fun j =>
      (Def.constProp B.H _).imp (Ale (q i) (q j))))
  exact h.and (Def.finite B.H (fun i => (Eval.axis_lt (q i) p).or
    (Eval.axis_eq (q i) (Eval.constAxis (brim B)))))

structure ReadPrice (B : Case n) [Dimension B] (Γ : Set (Y→B.U)) (p : Y→Price B m) : Prop where
  band : ReadFin B Γ (fun y => (ofLex (p y)).1)
  digit : ReadKey B Γ (fun y => (ofLex (p y)).2)

theorem ReadPrice.fixed (p : Price B m) : ReadPrice B Γ (fun _ => p) :=
  ⟨ReadFin.fixed _,ReadKey.fixed _⟩

theorem eqPrice (p : ReadPrice B Γ γ) (q : ReadPrice B Γ ε) :
    Def B.H Γ (fun y => γ y=ε y) :=
  ((eqFin p.band q.band).and (eqKey p.digit q.digit)).congr
    (fun _ => Prod.ext_iff.symm.trans ofLex.injective.eq_iff)

theorem ltPrice (p : ReadPrice B Γ γ) (q : ReadPrice B Γ ε) :
    Def B.H Γ (fun y => γ y<ε y) :=
  ((ltFin p.band q.band).or ((eqFin p.band q.band).and (ltKey p.digit q.digit))).congr
    (fun _ => Prod.Lex.lt_iff.symm)

theorem nePrice (p : ReadPrice B Γ γ) (q : ReadPrice B Γ ε) :
    Def B.H Γ (fun y => γ y≠ε y) := (eqPrice p q).neg
theorem lePrice (p : ReadPrice B Γ γ) (q : ReadPrice B Γ ε) :
    Def B.H Γ (fun y => γ y≤ε y) := (ltPrice q p).neg.congr fun _ => not_lt

theorem view_fee (p : Seen B Γ τ) : ReadPrice B Γ (fun y => (τ y).fee) :=
  ⟨p.band,p.digit⟩

theorem view_band (p : Seen B Γ τ) : ReadFin B Γ (fun y => (τ y).band) := p.band
theorem view_slot (p : Seen B Γ τ) : ReadFin B Γ (fun y => (τ y).slot) := p.phase

theorem same (p : Seen B Γ τ) (q : Seen B Γ σ) :
    Def B.H Γ (fun y => τ y=σ y) := by
  refine ((p.index.eq q.index).and (eqFin p.phase q.phase)).congr ?_
  exact fun _ => ⟨fun h => congrArg₂ ofIndex h.1 h.2,fun h => ⟨congrArg Moment.index h,congrArg Moment.slot h⟩⟩

theorem ltTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z<σ z) :=
  ((p.index.lt q.index).or ((p.index.eq q.index).and (ltFin p.phase q.phase))).congr
    (fun _ => (time_index _ _).symm)
theorem neTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z≠σ z) :=
  (same p q).neg
theorem leTime (p : Seen B Γ τ) (q : Seen B Γ σ) : Def B.H Γ (fun z => τ z≤σ z) :=
  (ltTime q p).neg.congr (fun _ => not_lt)

variable {W : Type} [Nonempty W] {e : W→B.U}
theorem liftM {x : Y×W→Moment B m} (h : ∀ z, x z=x (z.1,Classical.arbitrary W))
    (p : Seen B Γ (fun z => x (z,Classical.arbitrary W))) : Seen B (up Γ e) x := by
  have z := p.comp (Map.fst B.H Γ e)
  exact (show x=(fun z => x (z.1,Classical.arbitrary W)) from funext h).symm ▸ z


#print axioms ltPrice
#print axioms view_Allows
end
end YNext.Inside.Language.Multi
