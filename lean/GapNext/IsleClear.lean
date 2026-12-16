import GapNext.IslePocket

/-! A second child uses a smaller-distance clock whenever it does not itself own an exception and cannot see a maximal exception. -/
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

def Clear (δ n : ℕ) (D : Scores) (z : ℕ) :=
  ¬Marked n D z ∧
    ∀ {i x p}, Hazard n D i x p → x=p+δ → z<x → 0<D 0 z x → False

theorem Clear.trim (g : Clear δ n D z) (l : m≤n) : Clear δ m D z :=
  ⟨fun ⟨_,_,q⟩ => g.1 ⟨_,_,q.trim l⟩,fun e => g.2 (e.trim l)⟩

theorem Clear.read (g : Clear δ n D z) (l : Agree n D E) : Clear δ n E z :=
  ⟨fun ⟨_,_,q⟩ => g.1 ⟨_,_,q.read l.symm⟩,
    fun e h p q => g.2 (e.read l.symm) h p (q.trans_eq (l (by decide) p.le e.last).symm)⟩

theorem Clear.smaller (g : Clear (δ+1) n D z) (d : Chart (δ+1) n D) (l : z<n) :
    Soft δ (width n D z) (slice D z) := by
  apply reduce (sub d.relax l)
  intro t x p e h
  let v : View n D (z+1) (width n D z) (slice D z) := ⟨width_bound l D,fun _ _ _ => rfl⟩
  have w : Hazard n D (z+1+t) (z+1+x) (z+1+p) :=
    ⟨v.second e.second,Nat.add_lt_add_left e.lt _,v.at_col e.last,e.live,Nat.add_le_add_left e.left _,
      e.wide⟩
  exact g.2 w (by omega) (by omega) (d.d.descendant l (by omega) (by have := e.last;omega))

namespace Step
variable (H : Step δ D u c k j)
include H

theorem clear_payer (s : Second (u+1) D c) : Clear δ (u+1) D c := by
  refine ⟨Payment.payer_clear H,?_⟩
  intro i x p e t q v
  have b := H.chart.rule e
  rcases (Nat.le_of_lt_succ e.last).lt_or_eq with h|rfl
  · exact H.live.ne' (b.protect ⟨rfl,t⟩ s q v h H.un)
  obtain ⟨_,_,y⟩ := s
  obtain ⟨rfl,rfl⟩ := H.child y.last
  have := H.bottom rfl rfl
  have := b.hi
  omega

theorem came (e : Hazard (u+1) D z x p) (f : old c u x=old c u p+δ) : x=p+δ := by
  rcases H.sides e with l|l
  · rw [old_of_ge l,old_of_ge (l.trans (e.left.trans e.lt.le))] at f
    omega
  rw [old_of_lt l,old_of_lt (e.left.trans_lt (e.lt.trans l))] at f
  exact f

theorem earlier (s : Second (u+1) D z) (g : Clear δ (u+1) D z) (m : z<u) :
    Clear δ (u+(u-c)+1) (D.copy c u k j) z := by
  refine ⟨Payment.left_clear H g.1 m,?_⟩
  intro i x p e t q v
  rcases H.original e with ⟨f,h⟩|⟨i,y,a,rfl,rfl,rfl,h⟩
  · rw [Scores.copy,Score.copy_internal f] at v
    exact g.2 h t q v
  have r := H.came h t
  rcases lt_or_ge y c with l|l
  · rw [old_of_lt l] at q v
    rw [Scores.copy,Score.copy_internal (l.trans H.lt)] at v
    exact g.2 h r q v
  rcases lt_or_ge z c with b|b
  · rw [←old_of_lt (u:=u) b,H.old_live (b.le.trans l)] at v
    exact g.2 h r (b.trans_le l) v
  exact g.1 ⟨_,_,H.cross s b m l h.last v⟩

theorem later (g : Clear δ (u+1) D z) :
    Clear δ (u+(u-c)+1) (D.copy c u k j) (old c u z) := by
  refine ⟨Payment.right_clear H g.1,?_⟩
  intro i x p e t q v
  rcases H.original e with ⟨f,h⟩|⟨i,y,a,rfl,rfl,rfl,h⟩
  · have r : z<c := by by_contra t;rw [old_of_ge (not_lt.mp t)] at q;omega
    rw [old_of_lt r] at q v
    rw [Scores.copy,Score.copy_internal f] at v
    exact g.2 h t q v
  have l := (monotone c u).lt_iff_lt.mp q
  exact g.2 h (H.came h t) l ((H.old_live l.le).mp v)

#print axioms earlier
end Step
end Isle
end Twin
end GapStudy.GapNext.Leaf
