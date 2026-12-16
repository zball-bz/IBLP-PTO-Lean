import YNext.LimitedBound

/-! A fixed positive expansion of the last long row consists of
successive complete stairs. Reuse the numerical reassembly on the
same original base for every additional block. -/
namespace YNext.Inside.Tables
open GapStudy GapStudy.ThreeSort.Local GapStudy.ThreeSort.Local.Arith
open GapStudy.ThreeSort.Local.Arith.Moves
open IBLP IBLP.Shift Encodable
open scoped Classical Arith.Moves
noncomputable section
variable {X : Diagram} {i j u v : ℕ} {L : List ℕ}


theorem positive (d : ℕ) : 0<(active (level (d+1))).pivot := by
  rw [next,WF030.lastLine]
  exact Nat.succ_pos _

theorem result_at (A : World) (d h : ℕ) :
    ∀ s r, pile A s r=Arith.diagram A (level (d+1)) →
      Q A (block A s r (number A (h+1)))=Arith.diagram A (op (level (d+1)) (h+2)) := by
  apply Arith.transfer (P:=fun A => ∀ s r, pile A s r=Arith.diagram A (level (d+1)) →
      Q A (block A s r (number A (h+1)))=Arith.diagram A (op (level (d+1)) (h+2)))
  · unfold Arith.diagram
    route_form
  intro s r e
  rw [pile,append_std,diagram_std] at e
  rw [number_std,Q_std,block_std,WF030.Block.Q,diagram_std,expand_op (positive d)]
  exact congrArg encode (congrArg (fun X => expand X (h+1)) (encode_injective e))

variable {A : World} {s a u m x t j : A.N}

theorem repeat_stair (b : ASeat A s a u m x)
    (w : Triple A (sealedAt A s x) (tip A s)) (n : ¬start A s (tip A s))
    (q : Previous A (sealedAt A s x) (threeRow A (sealedAt A s x) (tip A s)) j t) :
    ∃ a' u' m' x', ASeat A (promoted A t 0) a' u' m' x' ∧
      Previous A (sealedAt A s x) (threeRow A (sealedAt A s x) (tip A s))
        (j+1) (sealedAt A (promoted A t 0) x') := by
  let d := sealedAt A s x
  let r := threeRow A d (tip A s)
  let k := block A d r j
  have l := b.live
  have z := b.stair.tack l.1.stem
  have ht := (z.node l.1.stem l.1.stem.top).start l.1.stem.top
  have f : flag A d (tip A s)=0 := of_not_not (fun g => n (ht.mpr g))
  have e := three_usual w.live.1 w.edge w.slot w.reach
  have p : ThreeWay A d r := threeWay w.edge w.slot w.cold
  have y := (three_read A (tip A s) (tip A d) (nxt A d)).2
  have g : Gate A k d := e.gate w.live (by rw [y.1];exact (zero_bound _ _).trans_lt w.edge.lt) j
  have u₀ : P A k=nxt A s := (blockP e.literal _ _).trans (y.1.trans z.endAt)
  have v : Moves.base A k=tip A s := (blockBase e.literal _ _).trans y.2.1
  have c : Supply A k d (promoted A t 0) := by
    have c₀ := p.supply w.live.1 e.literal g q w.live
    rw [highThree,y.2.1,f] at c₀
    exact c₀
  have t₀ := q.live w.live
  have t₁ : Live A (promoted A t 0) :=
    (promoted_prune t₀.1.stem (o:=0) (.inl ((p.high_slot e.literal q).trans_ne (pos_one A).ne'))).live t₀
  have h := z.prior g l w.live.1 t₁ u₀.le (fun i => (i.ne u₀).elim) (fun _ => c)
  have y₀ : Blue A s k (promoted A t 0) := by
    intro i a l₀ n₀
    apply h.narrow a l₀
    rw [v]
    exact lt_of_le_of_ne (l.1.stem.max _ a) fun t => n₀ (by rw [t,b.last])
  have v₀ := b.stair.survey g h b.one b.cold y₀
  have e₀ := v₀.step g c (fun _ _ => Identical.refl ..)
  exact ⟨_,_,_,_,b.receive v₀,.inr ⟨j,rfl,e₀.reply⟩⟩

#print axioms result_at
#print axioms repeat_stair
end
end YNext.Inside.Tables
