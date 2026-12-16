import GapBridge.OneSlotBound
import GapBridge.YLadder

/-!
# A lossless upper bound when the last physical layer has height at most one

The lower scores in the source are exact. On the last layer one positive
entry suffices. The rank induction adapts OneYTruth/PairPTO/Cofinal.lean,
WO-PTO-Lean e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OneY.PairPTO.Capped
open Numeric Native Ordinal
variable {s n m c u j k : ℕ} {D E F : Scores} {e : ℕ → ℕ}

structure ReadsTop (s n : ℕ) (D E : Scores) : Prop where
  low : ∀ i, i<s → D i = E i
  cap : ∀ x y, x < y → y < n → D s x y ≤ 1
  edge : ∀ x y, x < y → y < n → 0 < D s x y → 0 < E s x y

theorem top_copy {x y : ℕ} (_lt : x<y) (_cu : c<u) (ks : k ≤ s)
    (rule : k < s ∨ j = 0) :
    Scores.copy D c u k j s x y =
      if y<u then D s x y else if x<c then D s x (y-(u-c))
      else if x<u then 0 else D s (x-(u-c)) (y-(u-c)) := by
  have cap : Score.cap (D s) u k j s = 0 := by
    unfold Score.cap
    split <;> try omega
    split <;> omega
  simp only [Scores.copy,Score.copy,Score.seam,cap,Nat.zero_min, Score.updated_above ks]

namespace ReadsTop
theorem trim (p : ReadsTop s n D E) (h : m ≤ n) : ReadsTop s m D E :=
  ⟨p.low,fun x y l hy => p.cap x y l (hy.trans_le h),
   fun x y l hy => p.edge x y l (hy.trans_le h)⟩

theorem cost (p : ReadsTop s n D E) (cu : c < u) (hu : u < n)
    (lo : k < s+1) (pay : j+1 ≤ D k c u) :
    j+1 ≤ E k c u ∧ (k<s ∨ j=0) := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lo) with eq|l
  · subst k
    have cap := p.cap c u cu hu
    have := p.edge c u cu hu (by omega)
    omega
  · exact ⟨by rwa [← p.low k l],.inl l⟩

theorem copy (p : ReadsTop s n D E) (cu : c<u) (hu : u<n) (ks : k ≤ s)
    (r : k < s ∨ j=0) :
    ReadsTop s (n+(u-c)) (D.copy c u k j) (E.copy c u k j) := by
  refine ⟨fun i l => by rw [Scores.copy,Scores.copy,p.low i l],?_,?_⟩
  · intro x y l h
    rw [top_copy l cu ks r]
    split
    · exact p.cap _ _ l (by omega)
    split
    · exact p.cap _ _ (by omega) (by omega)
    split
    · decide
    · exact p.cap _ _ (by omega) (by omega)
  · intro x y l h
    rw [top_copy l cu ks r,top_copy l cu ks r]
    split
    · exact p.edge _ _ l (by omega)
    split
    · exact p.edge _ _ (by omega) (by omega)
    split
    · exact id
    · exact p.edge _ _ (by omega) (by omega)

theorem prep (p : ReadsTop s n D E) (q : Scores.Prepare (s+1) n D m F e) :
    ∃ G, SingleTop (s+1) n E m G e ∧ ReadsTop s m F G := by
  induction q with
  | refl => exact ⟨_,.refl,p⟩
  | @step m F e c u k j q cu hu ks pay ih =>
    obtain ⟨G,r,v⟩ := ih
    obtain ⟨w,h⟩ := v.cost cu hu ks pay
    exact ⟨_,.step r cu hu ks w (h.imp_left (by omega)),v.copy cu hu (by omega) h⟩

theorem turn (p : ReadsTop s n D E) (q : Scores.Round (s+1) n D m F) :
    ∃ G, SingleRound (s+1) n E m G ∧ ReadsTop s m F G := by
  obtain ⟨w,H,f,v,l,rfl⟩ := q
  obtain ⟨G,t,d⟩ := p.prep v
  exact ⟨_,⟨_,_,_,t,l,rfl⟩,d.trim l.le⟩

end ReadsTop

theorem dominate {t : GeneratedExpr} (sh : Shallow (s+1) t.val)
    (h : Reads (s+1) t.val D) (w : ReadsTop s t.val.values.length D E)
    (a : Acc (SingleTop.R (s+1)) (t.val.values.length,E)) : rho t ≤ a.rank := by
  induction t using generatedOrder.wf.induction generalizing D E with
  | h t ih =>
    apply le_of_forall_lt
    intro o ho
    obtain ⟨v,rfl,d⟩ := below_rho ho
    rcases (path_of_strictDescent d).eq_or_first_step with eq|⟨z,step,path⟩
    · exact ((ne_of_lt ho) (congrArg rho (Subtype.ext eq))).elim
    obtain ⟨k,hk⟩ := t.property
    let b : GeneratedExpr := ⟨z,k,hk.trans (path_of_strictDescent (.single step))⟩
    obtain ⟨F,q,g,l⟩ := round_of_step (native_pays _) sh h step
    obtain ⟨G,u,p⟩ := w.turn q
    have r : SingleTop.R (s+1) (z.values.length,G) (t.val.values.length,E) := u
    have lt : GeneratedLt b t := (generated_exprLt_iff
      OneYTruth.WellOrdering.expansion_wellFounded b t).mpr (.single step)
    exact lt_of_le_of_lt ((rho_le_of_path v b path).trans (ih b lt l g p (a.inv r)))
      (a.rank_lt_of_rel r)

structure Small (s : ℕ) (t : ZeroY.Expr) : Prop where
  shallow : Shallow (s+1) t
  low : ∀ i x y, i < s → x ≤ y → y < t.values.length →
      scores (word t) i x y = x+1
  cap : ∀ y, y < t.values.length → (level (word t) s).height y ≤ 1

theorem rank_le (t : GeneratedExpr) (w : Small s t.val) :
    rho t ≤ SingleTop.rank (s:=s+1) (by omega) t.val.values.length := by
  let D : Scores := fun i => if i<s then Scores.initial i else scores (word t.val) i
  have rd : Reads (s+1) t.val D := by
    intro i x y hi xy h
    dsimp only [D]
    split
    · next l => exact (w.low i x y l xy h).symm
    · rfl
  have q : ReadsTop s t.val.values.length D Scores.initial := by
    refine ⟨fun i l => if_pos l,?_,fun x _ _ _ _ => Nat.zero_lt_succ x⟩
    intro x y h l
    have b := (score_valid (level (word t.val) s) t.val.values.length).strict h l
    rw [score_diag] at b
    have a := w.cap _ l
    change (if s<s then Scores.initial s else score (level (word t.val) s)) x y ≤ 1
    rw [if_neg (lt_irrefl s)]
    omega
  exact dominate w.shallow rd q (SingleTop.acc (by omega) _)

#print axioms rank_le
end OneY.PairPTO.Capped
