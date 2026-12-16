import YNext.TightOld

/-! Put the top slots of one band before the mobile part of
the next band on the same axis. The zero-band mobile part is
never used, and the last band will be unrolled separately. -/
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


def TickFor (U : Moment B (m+1)) (p : Tick B (m-1)) :=
  (U.time.1.val=2*p.1.val+2 ∨ U.time.1.val=2*p.1.val+3) ∧ U.time.2=p.2

def Occurs (U : Moment B (m+1)) := U.owner<brim B ∨ ∃ p, TickFor U p

theorem TickFor.top (a : TickFor U p) : U.owner=brim B := by
  rcases (Canonical.le_height B.H U.owner).lt_or_eq with l|l
  · have h := a.1
    rw [Moment.early l] at h
    simp [Moment.prior] at h
  exact l

theorem TickFor.unique (a : TickFor U p) (b : TickFor U q) : p=q := by
  apply Prod.ext
  · have v := a.1
    have t := b.1
    apply Fin.ext;omega
  exact a.2.symm.trans b.2

theorem TickFor.early (a : TickFor U p) (e : U.time.1.val=2*p.1.val+2) :
    p.2<Clock.small B 3 := by
  rw [←a.2]
  rcases (Canonical.le_height B.H U.digit).lt_or_eq with l|l
  · rw [Moment.mobile a.top l] at e
    simp only [Moment.moving] at e
    omega
  rw [Moment.terminal a.top l]
  exact Clock.small_strict B U.slot.isLt

theorem TickFor.late (a : TickFor U p) (e : U.time.1.val=2*p.1.val+3) :
    Clock.small B 3≤p.2 := by
  rw [←a.2]
  rcases (Canonical.le_height B.H U.digit).lt_or_eq with l|l
  · rw [Moment.mobile a.top l]
    exact (Clock.small_pad B le_rfl _).trans (HullTriangle.rank_grows _ _)
  rw [Moment.terminal a.top l] at e
  simp only [Moment.fixed] at e
  omega

theorem TickFor.strict (a : TickFor U p) (b : TickFor V q) (h : U<V) : Before p q := by
  have y := a.1
  have z := b.1
  rcases Moment.strict h with w|⟨w,t⟩
  · change U.time.1.val<V.time.1.val at w
    rcases lt_or_ge p.1 q.1 with l|l
    · exact .inl l
    exact .inr ⟨Fin.ext (by omega),(a.early (by omega)).trans_le (b.late (by omega))⟩
  have e := congrArg Fin.val w
  exact .inr ⟨Fin.ext (by omega),a.2.symm.trans_lt (t.trans_eq b.2)⟩

theorem TickFor.inj (a : TickFor U p) (b : TickFor V p) : U=V := by
  rcases lt_trichotomy U V with h|h|h
  · exact (Before.irrefl _ (a.strict b h)).elim
  · exact h
  exact (Before.irrefl _ (b.strict a h)).elim

theorem TickFor.within (a : TickFor U p) :
    U.band.val<m ∧ (U.band.val=m-1 → U.digit<brim B) := by
  have e := a.1
  rcases (Canonical.le_height B.H U.digit).lt_or_eq with l|l
  · rw [Moment.mobile a.top l] at e
    simp only [Moment.moving] at e
    exact ⟨by omega,fun _ => l⟩
  rw [Moment.terminal a.top l] at e
  simp only [Moment.fixed] at e
  exact ⟨by omega,fun _ => by omega⟩

theorem placed (a : U.owner=brim B) (c : U.digit<brim B)
    (e : 0<U.band.val) (b : U.band.val<m) : Occurs U := by
  refine .inr ⟨(⟨U.band.val-1,by omega⟩,U.time.2),.inr ?_,rfl⟩
  rw [Moment.mobile a c];simp only [Moment.moving];omega

theorem closed_placed (a : U.owner=brim B) (c : U.digit=brim B)
    (b : U.band.val<m-1) : Occurs U := by
  refine .inr ⟨(⟨U.band.val,b⟩,U.time.2),.inl ?_,rfl⟩
  rw [Moment.terminal a c];rfl

#print axioms TickFor.strict
end
end YNext.Inside.Language
