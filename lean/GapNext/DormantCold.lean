import GapNext.DormantMove

/-! Until the final column touches a dormant pair, the lower band pays for every move. -/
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

theorem cold (ev : Events k j u D m E) (p : Far u D)
    (b : Nonempty (Mark (u+1) (blank D) β τ)) :
    Far m E ∧ Nonempty (Mark (m+1) (blank E) β τ) := by
  induction ev with
  | stop => exact ⟨p,b⟩
  | @step m c F ev f ih =>
    obtain ⟨w,⟨A⟩⟩ := ih
    obtain rfl := w.zero f
    have y := w.next f
    have q : Pay (blank F) (m+1) c m 0 j := ⟨A.d,f.lt,Nat.lt_succ_self _,f.tier,f.fee⟩
    obtain ⟨r⟩ := A.reflect q
    have z := mask_commute (j:=j) (D:=F) (k:=0) f.lt rfl f.tier (fun _ => true) (fun _ => rfl)
    refine ⟨y,?_⟩
    unfold blank
    rw [←z,show m+(m-c)+1=fresh (m+1) c m by unfold fresh;omega]
    exact ⟨A.update q r⟩

theorem near (p : Sleeping (u+1) D) (z : ¬ Far u D) :
    ∃ x y, Star D (u+1) x y ∧ u ≤ x+2 := by
  by_contra! a
  exact z ⟨p,fun s => a _ _ s⟩

theorem near_diagram (p : Sleeping n D) (l : n≤x+2) :
    Diagram n (active x D) := by
  have source {i j} (s : Star (active x D) n i j) : x ≤ i ∧ Star D n i j := by
    have a := s.hit
    unfold active mask at a
    split at a
    · omega
    next v =>
    exact ⟨le_of_not_gt fun z => v ⟨rfl,decide_eq_true z,s.lt.ne⟩,s.lt,s.last,a⟩
  refine ⟨mask_valid p.valid _,?_,?_,?_⟩
  · intro i j s
    have r := source s
    rw [active,mask,if_neg (fun e => r.1.not_gt (of_decide_eq_true e.2.1))]
    exact (p.stem r.2).top
  · intro i j s
    have o := p.stem (source s).2
    rw [active,low,o.height,o.floor]
  intro i j s a b f _ _ m t
  have := (source s).1
  omega

#print axioms cold
end Dormant
end GapStudy.GapNext.Leaf

