import YNext.Repoint

/-! Exchange of an endpoint of a cut. Only one boundary value
moves. Values strictly below the cut stay fixed. The same proof
handles the inverse exchange. -/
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

variable {δ : Hull.Gate B} {a b c : Ord B}


structure Exchange (B : Case n) where
  cut : Ord B
  source : Ord B
  target : Ord B
  fromCut : cut≤source
  toCut : cut≤target

namespace Exchange
variable {E : Exchange B}
def rev (E : Exchange B) : Exchange B := ⟨E.cut,E.target,E.source,E.toCut,E.fromCut⟩
@[simp] theorem reverse (E : Exchange B) : E.rev.rev=E := rfl
def Locus (E : Exchange B) (a : Ord B) := a<E.cut ∨ a=E.source
def swapAxis (E : Exchange B) (a : Ord B) := if a=E.source then E.target else a

@[simp] theorem move (E : Exchange B) : E.swapAxis E.source=E.target := if_pos rfl

theorem fixed (a₀ : a<E.cut) : E.swapAxis a=a := if_neg (a₀.trans_le E.fromCut).ne

theorem Locus.next (h : E.Locus a) : E.rev.Locus (E.swapAxis a) := by
  rcases h with p|rfl
  · rw [fixed p];exact .inl p
  exact .inr E.move

theorem Locus.back (h : E.Locus a) : E.rev.swapAxis (E.swapAxis a)=a := by
  rcases h with p|rfl
  · rw [fixed p];exact fixed (E:=E.rev) p
  rw [move];exact E.rev.move

theorem Locus.eq (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a=E.swapAxis b ↔ a=b :=
  ⟨fun t => by rw [←h.back,←k.back,t],congrArg _⟩

theorem Locus.lt (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a<E.swapAxis b ↔ a<b := by
  rcases h with p|rfl <;> rcases k with q|rfl
  · rw [fixed p,fixed q]
  · rw [fixed p,move]
    exact iff_of_true (p.trans_le E.toCut) (p.trans_le E.fromCut)
  · rw [fixed q,move]
    exact iff_of_false (q.trans_le E.toCut).not_gt (q.trans_le E.fromCut).not_gt
  exact iff_of_false (lt_irrefl _) (lt_irrefl _)

theorem Locus.le (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a≤E.swapAxis b ↔ a≤b := by rw [←not_lt,k.lt h,not_lt]

def Ready (E : Exchange B) (U : Moment B (m+1)) := E.Locus U.owner ∧ E.Locus U.digit

def shiftTime (E : Exchange B) (U : Moment B (m+1)) : Moment B (m+1) :=
  ⟨E.swapAxis U.owner,U.band,min (E.swapAxis U.digit) (E.swapAxis U.owner),U.slot,min_le_right ..⟩

@[simp] theorem own (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).owner=E.swapAxis U.owner := rfl
@[simp] theorem band (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).band=U.band := rfl
@[simp] theorem slot (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).slot=U.slot := rfl

theorem Ready.digit (h : E.Ready U) : (E.shiftTime U).digit=E.swapAxis U.digit :=
  min_eq_left ((h.2.le h.1).mpr U.below)

theorem Ready.next (h : E.Ready U) : E.rev.Ready (E.shiftTime U) :=
  ⟨h.1.next,by rw [h.digit];exact h.2.next⟩

theorem Ready.back (h : E.Ready U) : E.rev.shiftTime (E.shiftTime U)=U :=
  Moment.equal h.1.back rfl ((h.next.digit.trans (congrArg _ h.digit)).trans h.2.back) rfl

theorem Ready.lt (h : E.Ready U) (k : E.Ready V) :
    E.shiftTime U<E.shiftTime V ↔ U<V := by
  rw [Moment.compare,Moment.compare U V,own,own,h.digit,k.digit,h.1.lt k.1,
    h.1.eq k.1,h.2.lt k.2,h.2.eq k.2,band,band,slot,slot]

theorem Ready.bound (h : E.Ready U) (k : E.Ready V) (l : E.Ready W) :
    Bound (E.shiftTime U) (E.shiftTime V) (E.shiftTime W) ↔ Bound U V W := by
  rw [Bound,Bound,own,own,k.digit,l.digit,h.1.lt l.1,h.1.eq l.1,k.2.le l.2,band,band]

end Exchange

#print axioms Exchange.Ready.lt
end
end YNext.Inside.Language
