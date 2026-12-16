import ZThree.LoopGraph

/-! Agreement of a trace and the original Raw program for all
internal numerical arguments. The induction predicate is the
equivalence itself, represented at the low sort. -/
namespace GapStudy.ThreeSort.Local.Obj.ProgramRead
open Function Space OneY.PairPTO.ACA
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {R S : Obj D → Obj D → Prop} {c d : Nat.Partrec.Code}

theorem loop_eval (n : Numerical W) (p : Reads W c R) (q : Reads W d S)
    (a i y : M.N) :
    Loop R S (natObj D a) (natObj D i) (natObj D y) ↔
      D.B.ar.raw.run (.prec c d) (D.B.pack a i) y := by
  let B := D.B
  let w := B.ar.raw
  let P := fun i => ∀ y, Loop R S (natObj D a) (natObj D i) (natObj D y) ↔
    w.run (.prec c d) (B.pack a i) y
  have l : Link W (Loop R S (natObj D a)) := fun h k =>
    (loop_test n p.low q.low (Mark.const (Scope.down n.omega (nat_mem _ _))) h k).fast
  have e : Simple (numCtx M) P := by
    refine allN ?_
    intro X Γ π m y t
    have v := m.num (numId M)
    have k := (Num.const a).pair B.toGround (num v)
    exact (Link.on_nats l v t).iff
      ((k.rel (num t) (Raw.runIndex (.prec c d))).congr fun _ => w.graph _ _ _)
  refine (e.toDef false 0).strong B.ar.model (zero_iff.mpr B.low) ?_ i y
  intro j ih b
  constructor
  · rintro ⟨g,m,h,f⟩
    rcases h _ (nat_mem _ _) _ (nat_mem _ _) f with ⟨v,t⟩|⟨j',u,y',l,k,q',r⟩
    · obtain rfl := nat_inj D v
      exact (w.prec_zero _ _ _ _).mpr ((p.eval _ _).mp t)
    obtain ⟨k',rfl⟩ := (numbers _).mp u
    obtain ⟨y,rfl⟩ := (numbers _).mp l
    obtain rfl := (numeral_next _ _ _).mp k
    exact (w.prec_succ _ _ _ _ _).mpr
      ⟨_,(ih _ (B.ar.lt_succ k') _).mp ⟨g,m,h,q'⟩,(q.recur _ _ _ _).mp r⟩
  intro f
  rcases B.ar.pred j with rfl|⟨j,rfl⟩
  · exact Loop.start (nat_mem _ _) ((p.eval _ _).mpr ((w.prec_zero _ _ _ _).mp f))
  obtain ⟨z,v,t⟩ := (w.prec_succ _ _ _ _ _).mp f
  exact ((ih _ (B.ar.lt_succ j) _).mpr v).continue' (nat_mem _ _) (nat_mem _ _)
    (nat_mem _ _) (nat_mem _ _) (prev_next _ _) ((q.recur _ _ _ _).mpr t)

def Prec (R S : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ a, Here a ∧ ∃ i, Here i ∧ pack a i x ∧ Loop R S a i y

theorem prec (n : Numerical W) (p : Reads W c R) (q : Reads W d S) :
    Reads W (.prec c d) (Prec R S) := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m a s
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Z κ ρ l i t
    let w := m.trans l
    exact (plain_pack n (l.pull s) t (w.pull h)).and (loop_test n p.low q.low
      (l.pull s) t (w.pull k))
  intro x y
  constructor
  · rintro ⟨a,h,i,k,t,r⟩
    obtain ⟨a,rfl⟩ := (numbers _).mp h
    obtain ⟨i,rfl⟩ := (numbers _).mp k
    obtain rfl := (pack_eq _ _ _ _).mp t
    exact (loop_eval n p q _ _ _).mp r
  intro h
  let B := D.B.ar.raw
  exact ⟨_,nat_mem _ (B.left x),_,nat_mem _ (B.right x),
    (pack_eq _ _ _ _).mpr (B.pair_unpair x),(loop_eval n p q _ _ _).mpr
      (by rw [Ground.pack,B.pair_unpair];exact h)⟩

#print axioms prec
end GapStudy.ThreeSort.Local.Obj.ProgramRead
