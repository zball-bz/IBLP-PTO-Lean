import GapNext.LeafResult

/-! Tracing actual terminal charges. The rightmost column moves along with the
preparations and is removed exactly once at the end. The proof follows
OneY/PairPTO/NativeWindow and NativeRound of WO-PTO-Lean b4dc246 (Apache-2.0). -/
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

structure Fire (D : Scores) (u c k j : ℕ) : Prop where
  lt : c < u
  tier : k < 2
  fee : j+1 ≤ D k c u

inductive Events (k j u : ℕ) (D : Scores) : ℕ → Scores → Prop
  | stop : Events k j u D u D
  | step {m c : ℕ} {E : Scores} : Events k j u D m E → Fire E m c k j →
      Events k j u D (m+(m-c)) (E.copy c m k j)

theorem prepare {a : RootedRow} (b : BadAt a k j u c) (hk : k < 2)
    (init : ∀ {i p y}, i < 2 → p ≤ y → y ≤ u → D i p y = scores a i p y) (N : ℕ) :
    ∃ E, Events k j u D (u+Blocks.offset c u N) E ∧ Blocks.Window b 2 N E := by
  induction N with
  | zero =>
    simp only [Blocks.offset,Nat.zero_mul,Nat.add_zero]
    refine ⟨D,.stop,?_,?_⟩
    · intro i p y hi py yx
      simp only [Blocks.offset,Nat.zero_mul,Nat.add_zero] at yx
      exact (init hi py (Nat.le_of_lt yx)).trans (Blocks.first b i py yx).symm
    · intro i p y hi _ py yx
      simp only [Blocks.offset,Nat.zero_mul,Nat.add_zero,Blocks.raised_zero]
      exact init hi py yx
  | succ n ih =>
    obtain ⟨E,prep,w⟩ := ih
    have cx := Blocks.before b
    have st := prep.step (c:=c+Blocks.offset c u n)
      ⟨Nat.add_lt_add_right cx _,hk,w.pay hk⟩
    have := Blocks.succ_cut cx n
    rw [show u+Blocks.offset c u n+(u+Blocks.offset c u n-(c+Blocks.offset c u n)) =
      u+Blocks.offset c u (n+1) by omega] at st
    exact ⟨_,st,w.next⟩

theorem native (sh : Shallow 2 t) (rd : Reads 2 t D) (l : t.values.length = u+1)
    (e : Step v t) : ∃ k j E, Events k j u D v.values.length E ∧ Reads 2 v E ∧ Shallow 2 v := by
  obtain ⟨_,N,rfl⟩ := step_iff_nonempty.mp e
  cases g : findBadRoot t.values t.legal u with
  | none =>
    have del : (expand t N).values = t.values.take u := by
      have r : u=t.values.length-1 := by omega
      subst u
      exact expandValues_of_no_parent _ _ N ((findBadRoot_none_iff _ _ _).mp g)
    have p : (expand t N).values.length = u := by rw [del,List.length_take];omega
    refine ⟨0,0,D,by rw [p];exact .stop,?_,sh.expand N⟩
    intro i x y a b m
    rw [p] at m
    have prior : (word (expand t N)).row.AgreesBelow (word t).row u :=
      word_agrees (fun j hj => by rw [del,List.getElem?_take_of_lt hj])
    exact (rd a b (by omega)).trans (score_agrees prior m i).symm
  | some z =>
    obtain ⟨k,j,c⟩ := z
    have b : BadAt (word t) k j u c := (findBadRoot_sound _ _ _ g).2
    have size : (expand t N).values.length = u+Blocks.offset c u N := by
      have r : u=t.values.length-1 := by omega
      subst u
      change (expandValues t.values t.legal N).length = _
      rw [expandValues_of_badRoot _ _ _ g,reconstructedValues_length]
    obtain ⟨E,ev,w⟩ := prepare (D:=D) b (sh.bound (by omega) b)
      (fun {_ _ _} hi py yx => rd hi py (by omega)) N
    refine ⟨k,j,E,by rwa [size],?_,sh.expand N⟩
    intro i p y hi py hy
    rw [paid_score l b g N hy]
    exact w.visible hi py (size ▸ hy)

theorem Fire.low (f : Fire D u c k j) (a : D.Valid 2 (u+1)) : 0 < D 0 c u := by
  have t := f.fee
  rcases Nat.eq_zero_or_pos k with rfl|l
  · omega
  rw [a.lower l f.tier f.lt (Nat.lt_succ_self _) (by omega)]
  exact (a.layer (by decide : 0<2)).diag (f.lt.trans (Nat.lt_succ_self _))

theorem Fire.valid (f : Fire D u c k j) (a : D.Valid 2 (u+1)) :
    (D.copy c u k j).Valid 2 (u+(u-c)+1) := by
  rw [show u+(u-c)+1=u+1+(u-c) by omega]
  exact a.copy f.lt (Nat.lt_succ_self _) f.tier f.fee

#print axioms native
end Dormant
end GapStudy.GapNext.Leaf

