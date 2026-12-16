import GapNext.IsleCost

/-! Build an unrestricted account from the protected account. The former activation price is used only for the child that owns the exception. -/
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

open Broad.Clock (base_price whole bound)
noncomputable section
variable {M : Broad.Clock}

def secure (A : Covers δ M) : Book where
  fits n D := Chart (δ+1) n D
  permit D u _ k j := Bottom D u k j
  token := cost δ M
  limit := M.limit+1
  core f := f.d
  bounded f _ s := (cost_cap A f s.last).trans_lt (lt_add_of_pos_right _ one_pos)
  cut f _ l := ⟨f.trim l,fun s => cut_cost A f l s.last⟩
  transfer f l := ⟨f.read l,fun s => le_antisymm (read_cost A f l s.last)
    (read_cost A (f.read l) l.symm s.last)⟩
  pay f h l := by
    let p : Step (δ+1) _ _ _ _ _ := ⟨h,f,l⟩
    exact ⟨p.next,p.updated A⟩

def Short (δ : ℕ) (M : Broad.Clock) := ∀ {n D}, n≤δ+1 → Soft δ n D → M.domain n D

theorem begin {M : Broad.Clock} (A : Covers δ M) (B : Center β) (h : M.limit<depth β) :
    ∃ P : Broad.Clock, P.limit<depth β ∧ Short (δ+1) P := by
  obtain ⟨P,l,p⟩ := Broad.compile B (secure A) (fun _ _ e => e) (B.successor h)
  exact ⟨P,l,fun e g => p (small g e)⟩

structure Fits (δ : ℕ) (M : Broad.Clock) (n : ℕ) (D : Scores) : Prop where
  d : Soft δ n D
  read : ∀ {z}, Second n D z → M.inside n D z

theorem Fits.trim (g : Fits δ M n D) (q : m≤n) : Fits δ M m D := by
  refine ⟨g.d.trim q,?_⟩
  intro z s
  exact M.trim (g.read (second_mono s q)) (g.d.d.trim_width s.last q)

theorem Fits.transfer (g : Fits δ M n D) (l : Agree n D E) : Fits δ M n E := by
  refine ⟨g.d.read l,?_⟩
  intro z s
  have f := s.last
  have a := le_antisymm (l.width_le g.d.d f) (Agree.width_le l.symm (l.core g.d.d) f)
  unfold Broad.Clock.inside
  rw [←a]
  exact (M.transfer (g.read (Agree.second l.symm s)) (l.slice (width_bound f D))).1

theorem cut_price (g : Fits δ M n D) (q : m≤n) (s : Second m D z) :
    M.price m D z≤M.price n D z := by
  by_cases e : Marked n D z
  · exact (Broad.Clock.bound ((g.trim q).read s)).trans_eq (whole e).symm
  have t : ¬Marked m D z := by rintro ⟨_,_,s⟩;exact e ⟨_,_,s.trim q⟩
  rw [base_price e,base_price t]
  exact (M.restrict (g.read (second_mono s q)) (g.d.d.trim_width s.last q) (Agree.refl _ _)).2

theorem read_price (g : Fits δ M n D) (l : Agree n D E) (s : Second n D z) :
    M.price n E z=M.price n D z := by
  by_cases e : Marked n D z
  · obtain ⟨_,_,h⟩ := e
    rw [whole (show Marked n E z from ⟨_,_,h.read l⟩),whole (show Marked n D z from ⟨_,_,h⟩)]
  have t : ¬Marked n E z := by rintro ⟨_,_,s⟩;exact e ⟨_,_,s.read l.symm⟩
  have f := s.last
  have a := le_antisymm (l.width_le g.d.d f) (Agree.width_le l.symm (l.core g.d.d) f)
  rw [base_price e,base_price t,Broad.Clock.localTick,Broad.Clock.localTick,←a]
  exact (M.transfer (g.read s) (l.slice (width_bound f D))).2


#print axioms begin
#print axioms read_price
end
end Isle
end Twin
end GapStudy.GapNext.Leaf
