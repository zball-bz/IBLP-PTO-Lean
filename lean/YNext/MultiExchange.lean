import YNext.MultiShrink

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
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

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
omit [Dimension B] in
@[simp] theorem reverse (E : Exchange B) : E.rev.rev=E := rfl
def Locus (E : Exchange B) (a : Ord B) := a<E.cut ∨ a=E.source
def swapAxis (E : Exchange B) (a : Ord B) := if a=E.source then E.target else a

omit [Dimension B] in
@[simp] theorem move (E : Exchange B) : E.swapAxis E.source=E.target := if_pos rfl

omit [Dimension B] in
theorem fixed (a₀ : a<E.cut) : E.swapAxis a=a := if_neg (a₀.trans_le E.fromCut).ne

omit [Dimension B] in
theorem Locus.next (h : E.Locus a) : E.rev.Locus (E.swapAxis a) := by
  rcases h with p|rfl
  · rw [fixed p];exact .inl p
  exact .inr E.move

omit [Dimension B] in
theorem Locus.back (h : E.Locus a) : E.rev.swapAxis (E.swapAxis a)=a := by
  rcases h with p|rfl
  · rw [fixed p];exact fixed (E:=E.rev) p
  rw [move];exact E.rev.move

omit [Dimension B] in
theorem Locus.eq (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a=E.swapAxis b ↔ a=b :=
  ⟨fun t => by rw [←h.back,←k.back,t],congrArg _⟩

omit [Dimension B] in
theorem Locus.lt (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a<E.swapAxis b ↔ a<b := by
  rcases h with p|rfl <;> rcases k with q|rfl
  · rw [fixed p,fixed q]
  · rw [fixed p,move]
    exact iff_of_true (p.trans_le E.toCut) (p.trans_le E.fromCut)
  · rw [fixed q,move]
    exact iff_of_false (q.trans_le E.toCut).not_gt (q.trans_le E.fromCut).not_gt
  exact iff_of_false (lt_irrefl _) (lt_irrefl _)

omit [Dimension B] in
theorem Locus.le (h : E.Locus a) (k : E.Locus b) :
    E.swapAxis a≤E.swapAxis b ↔ a≤b := by rw [←not_lt,k.lt h,not_lt]


def Ready (E : Exchange B) (U : Moment B (m+1)) :=
  E.Locus U.owner ∧ ∀ i, ofLex U.digit i<E.cut ∨ ofLex U.digit i=brim B

def shiftTime (E : Exchange B) (U : Moment B (m+1)) : Moment B (m+1) :=
  {U with owner:=E.swapAxis U.owner}

@[simp] theorem own (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).owner=E.swapAxis U.owner := rfl
@[simp] theorem band (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).band=U.band := rfl
@[simp] theorem slot (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).slot=U.slot := rfl



@[simp] theorem digit (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).digit=U.digit := rfl

@[simp] theorem fee (E : Exchange B) (U : Moment B (m+1)) :
    (E.shiftTime U).fee=U.fee := rfl

theorem Ready.next (h : E.Ready U) : E.rev.Ready (E.shiftTime U) := ⟨h.1.next,h.2⟩

theorem Locus.undo (h : E.Locus U.owner) : E.rev.shiftTime (E.shiftTime U)=U :=
  Moment.equal h.back rfl rfl rfl

theorem Ready.back (h : E.Ready U) : E.rev.shiftTime (E.shiftTime U)=U := h.1.undo

theorem Ready.lt (h : E.Ready U) (k : E.Locus V.owner) :
    E.shiftTime U<E.shiftTime V ↔ U<V := by
  rw [Moment.lt_fee,Moment.lt_fee U V,own,own,h.1.lt k,h.1.eq k,fee,fee,slot,slot]

theorem Ready.low (h : E.Ready U) (k : E.Locus V.owner) (v : U.owner<V.owner) :
    U.owner<E.cut := by
  rcases h.1 with a|a
  · exact a
  rcases k with b|b
  · exact v.trans b
  exact ((a.trans b.symm).not_lt v).elim

theorem Ready.bound (h : E.Ready U) (k : E.Ready V) (l : E.Locus W.owner) (v : V.owner<U.owner) :
    Bound (E.shiftTime U) (E.shiftTime V) (E.shiftTime W) ↔ Bound U V W := by
  have e := k.low h.1 v
  rw [Bound,Bound,own,own,h.1.lt l,h.1.eq l,Ahead,Ahead,own,fixed e]
  rfl

theorem Ready.allow (h : E.Ready U) (k : Allows U.owner U.digit) :
    Allows (E.shiftTime U).owner (E.shiftTime U).digit := by
  refine ⟨k.1,fun i => ?_⟩
  rcases h.1 with a|a
  · rw [own,digit,fixed a]
    exact k.2 i
  rw [own,a,move,digit]
  exact (h.2 i).imp_left (fun t => t.trans_le E.toCut)

theorem Ready.adjacent (u : E.Ready U) (v : E.Ready V) (h : Adj U V) :
    Adj (E.shiftTime U) (E.shiftTime V) :=
  ⟨(u.1.eq v.1).mpr h.1,h.2⟩

theorem shift_mirrors (E : Exchange B) (h : Mirrors U V W) :
    Mirrors (E.shiftTime U) (E.shiftTime V) (E.shiftTime W) :=
  ⟨congrArg E.swapAxis h.1,h.2⟩

end Exchange

#print axioms Exchange.Ready.bound
#print axioms Exchange.Ready.allow
end
end YNext.Inside.Language.Multi
