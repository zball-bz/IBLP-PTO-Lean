import GapNext.BroadMove

/-! The inner clock can now be iterated through all finite interval depths without enlarging the outer endpoint. In particular the old protection clause is unnecessary for these blocks. -/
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

namespace Broad
open Latch

noncomputable section
def accounting (M : Clock) (short : Short M) : Book where
  fits := M.Fits
  permit D u _ k j := Bottom D u k j
  token := M.price
  limit := M.limit+1
  core f := f.d.d
  bounded f _ s := (Clock.bound (f.read s)).trans_lt (lt_add_of_pos_right _ one_pos)
  cut f _ l := ⟨f.trim l,Clock.cut_price f l⟩
  transfer f l := ⟨f.transfer l,Clock.read_price f l⟩
  pay f h l := Payment.prepared ⟨h,f.d,l⟩ f short

theorem extend {M : Clock} (h : M.limit<depth second) (short : Short M) :
    ∃ P : Clock, P.limit<depth second ∧ Short P ∧ ∀ {n D}, M.Fits n D → P.domain n D := by
  have A : Center second := center 2 (by decide) (by decide)
  obtain ⟨P,l,p⟩ := compile A (accounting M short) (fun _ _ e => e) (A.successor h)
  refine ⟨P,l,?_,p⟩
  intro n D f g
  apply p
  exact ⟨g,fun z => short ((width_lt z.last D).le.trans f) (sub g z.last)⟩

theorem levels (n : ℕ) :
    ∃ M : Clock, M.limit<depth second ∧ Short M ∧ ∀ {m D}, m<n → Soft m D → M.domain m D := by
  induction n with
  | zero =>
    obtain ⟨M,l,p⟩ := start
    exact ⟨M,l,p,fun h => by omega⟩
  | succ n ih =>
    obtain ⟨M,l,p,r⟩ := ih
    obtain ⟨P,k,s,b⟩ := extend l p
    refine ⟨P,k,s,?_⟩
    intro m D e f
    exact b ⟨f,fun z => r ((width_lt z.last D).trans_le (Nat.le_of_lt_succ e)) (sub f z.last)⟩

open OneY OneY.Numeric Native
theorem bound {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (f : Soft t.val.values.length D) : rho t < depth second := by
  obtain ⟨M,k,_,b⟩ := levels (t.val.values.length+1)
  have w := b (Nat.lt_succ_self _) f
  exact (M.native sh rd w).trans_lt ((M.bounded w).trans k)

#print axioms bound
end
end Broad
end Twin
end GapStudy.GapNext.Leaf
