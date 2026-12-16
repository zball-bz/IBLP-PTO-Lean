import GapNext.DormantMask

/-! A detached final component may be evaluated after masking the older high rows. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

def Barrier (h n : ℕ) (D : Scores) := ∀ {x y}, x<h → h≤y → y<n → D 0 x y=0

theorem valid_trim (p : D.Valid 2 n) (l : m≤n) : D.Valid 2 m := by
  constructor
  · intro i k
    let z := p.layer k
    exact ⟨fun v => z.diag (v.trans_le l),fun e v => z.bound e (v.trans_le l),
      fun e v => z.strict e (v.trans_le l), fun a b v => z.same a b (v.trans_le l)⟩
  exact fun a b e v => p.lower a b e (v.trans_le l)

theorem Barrier.trim (g : Barrier h n D) (l : m≤n) : Barrier h m D :=
  fun a b v => g a b (v.trans_le l)

theorem Barrier.left (g : Barrier h (u+1) D) (l : h≤u) (p : D.Valid 2 (u+1))
    (f : Fire D u c k j) : h≤c :=
  le_of_not_gt fun e => (f.low p).ne' (g e l (Nat.lt_succ_self _))

theorem Barrier.next (g : Barrier h (u+1) D) (l : h≤c) (v : c<u) (k j : ℕ) :
    Barrier h (u+(u-c)+1) (D.copy c u k j) := by
  intro x y a b s
  have t := a.trans_le l
  rw [Scores.copy,Score.copy]
  split
  · exact g a b (by omega)
  exact g a (by omega) (by omega)

theorem active_charge (f : Fire D u c k j) (d : Diagram (u+1) (active h D))
    (l : h≤c) : Pay (active h D) (u+1) c u k j := by
  refine ⟨d,f.lt,Nat.lt_succ_self _,f.tier,?_⟩
  rw [active,mask,if_neg (fun e => l.not_gt (of_decide_eq_true e.2.1))]
  exact f.fee

theorem active_commute (f : Fire D u c k j) (l : h≤c)
    (d : Diagram (u+1) (active h D)) :
    (active h D).copy c u k j = active h (D.copy c u k j) := by
  have z := (active_charge f d l).up_cap
  have q : Score.cap (D 1) u k j 1=0 := by
    have a := f.tier
    simpa only [Score.cap,if_neg (show ¬1<k by omega)] using z
  apply mask_commute f.lt q f.tier
  intro x
  simp only [orig]
  split
  · rfl
  simp only [decide_eq_decide]
  have := f.lt
  omega

theorem hot (ev : Events k j u D m E) (p : D.Valid 2 (u+1))
    (q : Barrier h (u+1) D) (l : h≤u)
    (b : Nonempty (Mark (u+1) (active h D) β τ)) :
    h≤m ∧ E.Valid 2 (m+1) ∧ Barrier h (m+1) E ∧ Nonempty (Mark (m+1) (active h E) β τ) := by
  induction ev with
  | stop => exact ⟨l,p,q,b⟩
  | @step m c E ev f ih =>
    obtain ⟨s,v,e,⟨A⟩⟩ := ih
    have a := e.left s v f
    have w := active_charge f A.d a
    obtain ⟨r⟩ := A.reflect w
    refine ⟨by omega,f.valid v,e.next a f.lt _ _,?_⟩
    rw [←active_commute f a A.d,show m+(m-c)+1=fresh (m+1) c m by unfold fresh;omega]
    exact ⟨A.update w r⟩

#print axioms hot
end Dormant
end GapStudy.GapNext.Leaf

