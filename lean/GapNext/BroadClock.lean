import GapNext.LatchPrefixes

/-! A rank for genuine low bottom payments. The sole extra hypothesis is that the terminal height is two in that case. It is hereditary on every interior interval. -/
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

structure Clock where
  domain : ℕ → Scores → Prop
  tick : ℕ → Scores → O
  limit : O
  bounded : ∀ {n D}, domain n D → tick n D < limit
  trim : ∀ {n D}, domain n D → ∀ {m}, m≤n → domain m D
  drops : ∀ {n D}, domain n D → ∀ {m}, m<n → tick m D < tick n D
  transfer : ∀ {n D E}, domain n D → Agree n D E → domain n E ∧ tick n E=tick n D
  prepare : ∀ {u D c k j}, domain (u+1) D → Fire D u c k j → Bottom D u k j →
    domain (u+(u-c)+1) (D.copy c u k j) ∧ tick (u+(u-c)+1) (D.copy c u k j)≤tick (u+1) D

def Permissive (G : Book) := ∀ {D u c k j}, G.fits (u+1) D → Move D u c k j →
  Bottom D u k j → G.permit D u c k j

noncomputable def install (G : Book) (β τ : Point (s+1)) (p : Permissive G)
    (r : ∀ {n D}, G.fits n D → Nonempty (Plan G n D β τ)) : Clock where
  domain := G.fits
  tick := G.value β
  limit := depth τ+1
  bounded h := by
    obtain ⟨A⟩ := r h
    exact (Book.estimate A).trans_lt (lt_add_of_pos_right _ one_pos)
  trim h _ l := (G.cut h l).1
  drops h _ l := Book.strict (r h) l
  transfer h g := ⟨(G.transfer h g).1,le_antisymm (Book.agree_le (r h) g)
    (Book.agree_le (r (G.transfer h g).1) g.symm)⟩
  prepare h f b := by
    let m : Move _ _ _ _ _ := ⟨f,G.core h⟩
    let q : Billing G _ _ _ _ _ := ⟨m,p h m b⟩
    exact ⟨q.done h,Book.paid (r h) q⟩

theorem compile (A : Center β) (G : Book) (p : Permissive G) (e : G.limit<depth β) :
    ∃ M : Clock, M.limit<depth β ∧ ∀ {n D}, G.fits n D → M.domain n D := by
  obtain ⟨v,r,t,i,h,a,b,c,d,f⟩ := A.next (A.budget G e)
  let M := install G v t p (fun q => G.uniform q h.le a b f)
  exact ⟨M,A.successor (Dynamic.depth_lt (c.trans d)),fun h => h⟩

namespace Clock
variable (M : Clock)

theorem restrict (e : M.domain n D) (l : m≤n) (q : Agree m D E) :
    M.domain m E ∧ M.tick m E≤M.tick n D := by
  have p := M.transfer (M.trim e l) q
  exact ⟨p.1,p.2.trans_le (l.lt_or_eq.elim (fun r => (M.drops e r).le)
    (fun h => h ▸ le_rfl))⟩

def inside (n : ℕ) (D : Scores) (z : ℕ) := M.domain (width n D z) (slice D z)
def localTick (n : ℕ) (D : Scores) (z : ℕ) := M.tick (width n D z) (slice D z)

open OneY OneY.Numeric Native
theorem steps (e : Events k j u D m E) (b : Bottom D u k j) (h : M.domain (u+1) D) :
    Bottom E m k j ∧ M.domain (m+1) E ∧ M.tick (m+1) E≤M.tick (u+1) D := by
  induction e with
  | stop => exact ⟨b,h,le_rfl⟩
  | step _ f ih =>
    have q := M.prepare ih.2.1 f ih.1
    exact ⟨ih.1.next f,q.1,q.2.trans ih.2.2⟩

theorem native {t : GeneratedExpr} (sh : Shallow 2 t.val) (rd : Reads 2 t.val D)
    (p : M.domain t.val.values.length D) : rho t≤M.tick t.val.values.length D := by
  generalize h : M.tick t.val.values.length D=α
  induction α using WellFoundedLT.induction generalizing t D with
  | ind α ih =>
    apply Dormant.from_steps
    intro w e
    have v := List.length_pos_iff.mpr (step_iff_nonempty.mp e).1
    let u := t.val.values.length-1
    have l : t.val.values.length=u+1 := by unfold u;omega
    obtain ⟨k,j,E,b,q,r,v⟩ := Latch.native sh rd l e
    rw [l] at p h
    obtain ⟨_,s,a⟩ := M.steps q b p
    have g := Nat.lt_succ_self w.val.values.length
    have y := ((M.drops s g).trans_le a).trans_eq h
    exact (ih _ y v r (M.trim s g.le) rfl).trans_lt y

#print axioms native
end Clock
end Broad
end Twin
end GapStudy.GapNext.Leaf
