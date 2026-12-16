import YNext.AddLog

/-! Removing the strict clock guard from a fixed run. A proof
of tightness for *each* update ensures this is valid on the entire
nonstandard history. -/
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
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


theorem backtrack {P : B.N→Prop}
    (f : BoundedDef.Def B.V {Case.Val B} P) (a : P i)
    (h : ∀ j, j< i → P (j+1) → P j) (j) (z : j≤ i) : P j := by
  have t : BoundedDef.Def B.V {Case.Val B} (fun j => P (i-j)) :=
    BoundedDef.Eval.useNum (H:=B.H) (S:=fun z => P z.2)
      (nsub (num_const i) (selfN B)).forget
      (f.comp Prod.snd (by rintro _ rfl;exact BoundedDef.Term.snd _ _))
  have p : ∀ j, P (i-j) := by
    apply Case.walk _ t
    · rwa [tsub_zero]
    intro j e
    rw [←add_one]
    rcases lt_or_ge j i with l|l
    · have g := tsub_lt_self ((zero_bound B.A _).trans_lt l) (show 0<j+1 from 
        (zero_bound B.A _).trans_lt (lt_succ.mpr le_rfl))
      apply h _ g
      rwa [tsub_add_eq_tsub_tsub,tsub_add_cancel_of_le ((le_tsub_iff_left l.le).mpr (succ_le.mpr l))]
    rw [tsub_eq_zero_of_le (l.trans (add_right_more _ _ _))]
    rwa [tsub_eq_zero_of_le l] at e
  exact (tsub_tsub_cancel_of_le z) ▸ p (i-j)

theorem Fault.fits (b : Fault T R s h) (v : Fits U s) (i) (l : i≤depth h) :
    Fits U (state h i) := by
  have t : Def B.H {Case.Val B} (fun j => Fits U (state h j)) := by
    have e := selfN B
    inside_form
  refine backtrack t.forget (by rw [b.1];exact v) ?_ _ l
  intro j g w
  have a := (b.2.1 j g).2
  exact ⟨a.legal,a.deadline w.1 w.2⟩

theorem Call.early (b : Call R s k g) (p : Under U s) :
    Call (Until U R) s k g := ⟨b.1,p.1 _ b.1.1.cut,b.2⟩
theorem Call.remove (b : Call (Until U R) s k g) :
    Call R s k g := ⟨b.1,b.2.2⟩

theorem Fault.early (b : Fault T R s h) (p : Fits U s) : Fault T (Until U R) s h := by
  refine ⟨b.1,?_,?_⟩
  · intro j l
    obtain ⟨c,a⟩ := b.2.1 j l
    exact ⟨Call.early c (b.fits p _ (succ_le.mpr l)).2,a⟩
  rcases b.2.2 with c|⟨c,l⟩
  · exact .inl c
  exact .inr ⟨Call.early c (b.fits p _ (zero_bound B.A _)).2,l⟩

theorem Fault.remove (b : Fault T (Until U R) s h) : Fault T R s h := by
  refine ⟨b.1,?_,?_⟩
  · intro j l
    obtain ⟨c,a⟩ := b.2.1 j l
    exact ⟨Call.remove c,a⟩
  rcases b.2.2 with c|⟨c,l⟩
  · exact .inl c
  exact .inr ⟨Call.remove c,l⟩

structure Game (T : Case.Table B) (R : Table B (m+1)) : Prop where
  known : ∃ z : B.U, ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄, Term B.H Γ (fun _=>z) →
    Knows B Γ (fun _ => R)
  read : ∀ U s, R U s ↔ Under U s ∧ Clear T R s

theorem game_exists (T : Case.Table B) (m : ℕ) (count : 2*(m+1)+1<n) :
    ∃ R : Table B (m+1), Game T R := by
  obtain ⟨R,z,u,p⟩ := (game T m).solve count
  refine ⟨R,⟨z,u⟩,fun U s => (p U s).trans ?_⟩
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun ⟨_,e⟩ => c ⟨_,e.early ⟨b,a⟩⟩⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,b,fun ⟨_,e⟩ => c ⟨_,e.remove⟩⟩

theorem Game.fits (a : Game T R) (p : R U s) : Fits U s :=
  let h := (a.read _ _).mp p
  ⟨h.2.1,h.1⟩

theorem Game.limit (a : Game T R) (p : R U s) (d : Under V s) : R V s :=
  (a.read _ _).mpr ⟨d,((a.read _ _).mp p).2⟩

theorem Game.step (a : Game T R) (p : R U s) (c : Call R s k g) :
    ∃ d, Use m s k g d ∧ R U d := by
  obtain ⟨v,b⟩ := (a.read _ _).mp p
  obtain ⟨d,t,x⟩ := b.play c
  exact ⟨d,t,(a.read _ _).mpr ⟨t.deadline b.1 v,x⟩⟩

#print axioms backtrack
#print axioms game_exists
#print axioms Game.step
end
end YNext.Inside.Language
