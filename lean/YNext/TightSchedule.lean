import YNext.TightTicks

/-! A single schedule for all nonfinal mobile bands. The earlier
old-owner history may be read uniformly within each new clause. -/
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

open Clock (Tick Before Oracle Known Program Guard Calc)
variable {p q : Tick B (m-1)}


theorem tick_test (v : Seen B Γ t₁) (i : Fin (m-1)) {o : Y→Stage B}
    (e : Term B.H Γ (Clock.mark B ∘ o)) :
    Def B.H Γ (fun y => TickFor (t₁ y) (i,o y)) := by
  refine v.at_time (P:=fun y t =>
    (t.1.val=2*i.val+2 ∨ t.1.val=2*i.val+3) ∧ t.2=o y) ?_
  intro J Θ π h j d u
  have t := u.at_tick (Calc.keep (x:=o ∘ π) (h.term e)) i i
  exact (Def.constProp B.H (j.val=2*i.val+2 ∨ j.val=2*i.val+3)).and
    (t.congr (Q:=fun z => d z=o (π z)) fun z => by simp [comp_apply])

def shared (T : Case.Table B) (P : Oracle B (m-1)) : Table B (m+1) :=
  fun U s => (U.owner<brim B ∧ unionAt (game T m) U s) ∨
    ∃ p, TickFor U p ∧ P p s

theorem shared_old {P : Oracle B (m-1)} (h : U.owner<brim B) :
    shared T P U s ↔ unionAt (game T m) U s := by
  constructor
  · rintro (p|⟨_,a,_⟩)
    · exact p.2
    exact (h.ne a.top).elim
  exact fun v => .inl ⟨h,v⟩

theorem TickFor.access {P : Oracle B (m-1)} (h : TickFor U p) :
    shared T P U s ↔ P p s := by
  constructor
  · rintro (q|⟨j,k,v⟩)
    · exact (q.1.ne h.top).elim
    exact k.unique h ▸ v
  exact fun v => .inr ⟨_,h,v⟩

theorem shared_early {P : Oracle B (m-1)} (h : U.owner<brim B) :
    Until U (shared T P)=Until U (unionAt (game T m)) :=
  until_eq (fun _ v _ => shared_old ((Moment.owner_le v.le).trans_lt h))

theorem shared_guard (T : Case.Table B) (P : Oracle B (m-1)) (h : TickFor U p) :
    Until U (shared T (Guard P p))=Until U (shared T P) := by
  apply until_eq
  intro V q x
  exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun e =>
    and_iff_right (e.strict h q))

theorem shared_known (T : Case.Table B) {P : Y→Oracle B (m-1)} (v : Known B Γ P) :
    Knows B Γ (m:=m+1) (fun z => shared T (P z)) := by
  intro Z Δ π l t x u h
  have w : Def B.H Δ (fun z => ∃ i : Fin (m-1), ∃ o,
      TickFor (t z) (i,o) ∧ P (π z) (i,o) (x z)) := by
    refine Def.any B.H (fun i => Local.Triangle.exOrd ?_)
    intro K Θ ρ a o d
    exact (tick_test (u.comp a) i (o:=o) d).and
      (v _ (l.trans a) i o (x ∘ ρ) d (a.term h))
  have k := (Eval.axis_lt u.owner (Eval.constAxis (brim B))).and
    (view_unionAt (game T m) u (object h))
  exact k.or (w.congr fun _ => ⟨fun ⟨i,o,e⟩ => ⟨(i,o),e⟩,fun ⟨j,e⟩ => ⟨j.1,j.2,e⟩⟩)

def activeGame (T : Case.Table B) (m : ℕ) : Program B (m-1) where
  body p x P := ∃ U, TickFor U p ∧ respond (game T m) (shared T P) U x
  small := by
    intro Y Γ i o x P e p t
    refine Clock.exMoment ?_
    intro J Δ π h U u
    exact (tick_test u i (o:=o ∘ π) (h.term e)).and
      (view_respond (game T m) (shared_known T (t.comp h)) u
        (object (u:=x ∘ π) (h.term p)))

#print axioms activeGame
end
end YNext.Inside.Language
