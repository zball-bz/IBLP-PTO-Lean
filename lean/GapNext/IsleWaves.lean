import GapNext.IsleMove

/-! An arbitrary finite nesting of short pockets fits below the same point of the order. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
noncomputable section
def accounting (M : Broad.Clock) (short : Short δ M) : Book where
  fits := Fits δ M
  permit D u _ k j := Bottom D u k j
  token := M.price
  limit := M.limit+1
  core f := f.d.d
  bounded f _ s := (Clock.bound (f.read s)).trans_lt (lt_add_of_pos_right _ one_pos)
  cut f _ l := ⟨f.trim l,cut_price f l⟩
  transfer f l := ⟨f.transfer l,read_price f l⟩
  pay f h l := Payment.prepared ⟨h,f.d,l⟩ f short

theorem extend (A : Center β) {M : Broad.Clock} (h : M.limit<depth β) (short : Short δ M) :
    ∃ P : Broad.Clock, P.limit<depth β ∧ Short δ P ∧ ∀ {n D}, Fits δ M n D → P.domain n D := by
  obtain ⟨P,l,p⟩ := compile A (accounting M short) (fun _ _ e => e) (A.successor h)
  refine ⟨P,l,?_,p⟩
  intro n D f g
  apply p
  exact ⟨g,fun z => short ((width_lt z.last D).le.trans f) (sub g z.last)⟩

theorem levels (A : Center β) {M : Broad.Clock} (h : M.limit<depth β) (t : Short δ M) (n : ℕ) :
    ∃ M : Broad.Clock, M.limit<depth β ∧ Short δ M ∧ ∀ {m D}, m<n → Soft δ m D → M.domain m D := by
  induction n with
  | zero =>
    exact ⟨M,h,t,fun e => by omega⟩
  | succ n ih =>
    obtain ⟨M,l,p,r⟩ := ih
    obtain ⟨P,k,s,b⟩ := extend A l p
    refine ⟨P,k,s,?_⟩
    intro m D e f
    exact b ⟨f,fun z => r ((width_lt z.last D).trans_le (Nat.le_of_lt_succ e)) (sub f z.last)⟩

#print axioms levels
end
end Isle
end Twin
end GapStudy.GapNext.Leaf
