import YNext.TightTables

/-! The whole lower-owner recursion costs no additional axis in
the ambient model. Definable initial solutions are separated on
old sets of bounded configurations, then read by old existential
quantification. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

open YNext.Inside.Inner (Unary Relation)
variable {p₀ q₀ r₀ : B.O}


theorem moment_induct {P : Moment B (m+1)→Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y→B.U)} (t : Y→Moment B (m+1)), Seen B Γ t →
      Def B.H Γ (fun y => P (t y)))
    (step : ∀ U, (∀ V, V<U → P V) → P U) : ∀ U, P U := by
  let Q := fun j : Clock.Tick B (Moment.count (m+1)) => ∀ U, Moment.time U=j → P U
  have f : ∀ i, BoundedDef.Def B.V {Clock.mark B} (fun y => Q (i,y)) := by
    intro i
    refine exposed (Clock.allMoment ?_)
    intro Y Γ π h t v
    have e : Term B.H (params {Clock.mark B}) (Clock.mark B) := available (.inl rfl)
    exact (v.matches i (o:=π) (h.term e)).imp (d _ v)
  have a : ∀ j, Q j := by
    apply Clock.induct Q f
    intro j ih U b
    exact step U (fun V k => ih _ (b ▸ Moment.strict k) V rfl)
  exact fun U => a _ _ rfl

variable {Φ : Script B (m+1)}

theorem Precise.read (u : Precise Φ U) (x : B.O) :
    unionAt Φ U x ↔ respond Φ (unionAt Φ) U x := by
  constructor
  · rintro ⟨g,h,e⟩
    exact (u.2 _ h _).mp e
  intro y
  obtain ⟨g,h⟩ := u.1
  exact ⟨g,h,(u.2 _ h _).mpr y⟩

theorem until_eq {R S : Table B (m+1)} (t : ∀ V, V<U → ∀ s, R V s ↔ S V s) :
    Until U R=Until U S := by
  funext V s
  exact propext (and_congr_right fun u => t _ u _)

theorem determined (a : Through Φ g U) (h : ∀ V, V<U → Precise Φ V) (x : B.O) :
    MatrixAt g U x ↔ respond Φ (unionAt Φ) U x := by
  have p : Until U (MatrixAt g)=Until U (unionAt Φ) := by
    apply until_eq
    intro V e s
    have u : Through Φ g V := fun W l => a _ (l.trans e.le)
    exact ((h _ e).2 _ u _).trans ((h _ e).read s).symm
  rw [a U le_rfl x,respond,respond,p]

theorem tabulate (h : U.owner<brim B) (t : ∀ V s, respond Φ (unionAt Φ) V s → Fits V s) :
    ∃ g, ∀ V, V≤U → ∀ s, MatrixAt g V s ↔ respond Φ (unionAt Φ) V s := by
  let P := fun z => ∃ V, V≤U ∧ ∃ s, z=box (packet V) s ∧ respond Φ (unionAt Φ) V s
  have d : Unary B P := by
    intro Y Γ x w
    refine Clock.exMoment ?_
    intro J Δ π l v p
    refine (leTime p (Seen.fixed U)).and (exObj ?_)
    intro Z Θ ρ k y e
    have u := p.comp k
    exact (equal (w.comp _ (l.trans k)) (code_box (send u) e)).and
      (view_respond Φ (known_union Φ _) u e)
  obtain ⟨s,m⟩ := bundle (B:=B) ⟨U.owner,h⟩
  obtain ⟨g,r⟩ := d.separate s
  refine ⟨g,fun V u x => (r _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,W,_,y,e,p⟩
    obtain ⟨a,b⟩ := box_same e
    obtain rfl := packet_inj a
    exact b.symm ▸ p
  intro p
  have b := Moment.owner_le u
  exact ⟨m.pair _ _ (m.label b) (m.saved (t _ _ p) b),_,u,_,rfl,p⟩

theorem old_precise (Φ : Script B (m+1)) (t : ∀ V s, respond Φ (unionAt Φ) V s → Fits V s) :
    ∀ U, U.owner<brim B → Precise Φ U := by
  refine moment_induct (P:=fun U => U.owner<brim B → Precise Φ U) ?_ ?_
  · intro Y Γ u p
    exact (Eval.axis_lt p.owner (Eval.constAxis _)).imp (view_Precise Φ p)
  intro U ih l
  have w : ∀ V, V<U → Precise Φ V :=
    fun V v => ih _ v ((Moment.owner_le v.le).trans_lt l)
  refine ⟨?_,fun g p => determined p w⟩
  obtain ⟨g,p⟩ := tabulate l t
  refine ⟨g,fun V v x => (p V v x).trans ?_⟩
  have z : Until V (MatrixAt g)=Until V (unionAt Φ) :=
    until_eq fun W h s => (p W (h.le.trans v) s).trans ((w _ (h.trans_le v)).read s).symm
  rw [respond,respond,z]

theorem old_game (T : Case.Table B) (m : ℕ) : ∃ R : Table B (m+1),
    (∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Knows B Γ (fun _ => R)) ∧
    ∀ U, U.owner<brim B → ∀ s, R U s ↔ Under U s ∧ Clear T (Until U R) s :=
  ⟨unionAt (game T m),fun _ _ => known_union _ _,fun _ h =>
    (old_precise (game T m) (fun _ _ p => ⟨p.2.1,p.1⟩) _ h).read⟩

#print axioms old_precise
#print axioms old_game
end
end YNext.Inside.Language
