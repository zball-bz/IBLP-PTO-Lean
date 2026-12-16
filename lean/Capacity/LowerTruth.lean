import Capacity.Circuit

/-! Gate truth by structural induction. Witness streams are read
simultaneously, so even unbounded numerical arguments are allowed. -/
namespace GapStudy.Refutation.Circuit
open ThreeSort Scale
variable {C : Scale} {L : Ledger C} {K : Circuit L} {x : C.Seq}
  {a : L.Names x} {t : C.Stream K.M x}

theorem nand (h : K.Works) {p q : Gate} (g : K.Good (.nand p q : Gate).depth t a) :
    K.Proves (.nand p q) t a ↔ ∀ ⦃y⦄ (f : C.Arrow x y),
    ¬ (K.Proves p (C.along K.M f t) (L.view.move f a) ∧
       K.Proves q (C.along K.M f t) (L.view.move f a)) := by
  rw [decide h g (Nat.zero_lt_succ _)]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    not_congr (hit_and (Q:=K.pos q) (h.transport p))

theorem barN (h : K.Works) {p : Gate} (g : K.Good (Gate.bar .num p).depth t a) :
    K.Proves (.bar .num p) t a ↔ ∀ ⦃y⦄ (f : C.Arrow x y) (n : ℕ → ℕ),
      ¬ K.Proves p (C.along K.M f t) ((L.view.move f a).number n) := by
  rw [decide h g (Nat.zero_lt_succ _),miss_of_at (K.challenge_keep h _)]
  constructor
  · intro b y f n e
    obtain ⟨z,k,r⟩ := Hit.now e
    apply b (thenMap f k)
    intro i
    have d := r i
    rw [← pack_move,Worlds.move_number,pack,Ledger.row_number] at d
    simp only [along_comp,← pack_move,pack,L.row_move]
    exact ⟨n (k.ix i),d⟩
  intro b y f r
  have e : ∀ i, ∃ n : ℕ, K.pos p (w:=y.atN i)
      (C.along K.M f t i,(L.row (L.view.move f a) i).number n) := r
  choose n d using e
  apply b f n
  apply At.hit _ (h.transport _)
  intro i
  rw [pack,Ledger.row_number]
  exact d i

theorem barR (h : K.Works) {p : Gate} (g : K.Good (Gate.bar .real p).depth t a) :
    K.Proves (.bar .real p) t a ↔ ∀ ⦃y⦄ (f : C.Arrow x y) (n : C.Stream L.R y),
      ¬ K.Proves p (C.along K.M f t) ((L.view.move f a).real n) := by
  rw [decide h g (Nat.zero_lt_succ _),miss_of_at (K.challenge_keep h _)]
  constructor
  · intro b y f n e
    obtain ⟨z,k,r⟩ := Hit.now e
    apply b (thenMap f k)
    intro i
    have d := r i
    rw [← pack_move,Worlds.move_real,pack,Ledger.row_real] at d
    simp only [along_comp,← pack_move,pack,L.row_move]
    exact ⟨C.along L.R k n i,d⟩
  intro b y f r
  have e : ∀ i, ∃ n : L.R.D (y.atN i), K.pos p (w:=y.atN i)
      (C.along K.M f t i,(L.row (L.view.move f a) i).real n) := r
  choose n d using e
  apply b f n
  apply At.hit _ (h.transport _)
  intro i
  rw [pack,Ledger.row_real]
  exact d i

theorem bar_iff (M : Worlds C.site) (p : Low) (k : Kind) (a : M.Args x) :
    M.low M.raw a (.all k (.neg p)) ↔
    match k with
    | .num => ∀ ⦃y⦄ (f : C.Arrow x y) (n : M.N.D y),
      ¬ M.low M.raw ((M.move f a).number n) p
    | .real => ∀ ⦃y⦄ (f : C.Arrow x y) (z : M.R.D y),
      ¬ M.low M.raw ((M.move f a).real z) p := by
  cases k
  · constructor
    · exact fun h _ f z => M.low_refute (h f z)
    intro h y f z u k
    rw [Worlds.move_number,← Worlds.move_comp]
    exact h _ _
  constructor
  · exact fun h _ f z => M.low_refute (h f z)
  intro h y f z u k
  rw [Worlds.move_real,← Worlds.move_comp]
  exact h _ _

theorem truth (h : K.Works) (p : Gate) (g : K.Good p.depth t a) :
    K.Proves p t a ↔ L.view.low L.view.raw a p.form := by
  induction p generalizing x t a with
  | eq i j | rel _ i j => exact late_hit _ (fun _ _ _ => Iff.rfl)
  | mem | elem => exact Iff.rfl
  | nand p q ip iq =>
    rw [nand h g,Gate.form,Worlds.low]
    refine forall_congr' fun _ => forall_congr' fun f => not_congr (and_congr (ip ?_) (iq ?_))
    · exact (g.keep h f).drop h (by rw [Gate.depth];omega)
    exact (g.keep h f).drop h (by rw [Gate.depth];omega)
  | bar k p ih =>
    rw [Gate.form,bar_iff]
    have d := g.drop h (show p.depth ≤ (Gate.bar k p).depth from Nat.le_succ _)
    cases k with
    | num =>
      rw [barN h g]
      exact forall_congr' fun _ => forall_congr' fun f =>
        forall_congr' fun n => not_congr (ih ((d.keep h f).number h n))
    | real =>
      rw [barR h g]
      exact forall_congr' fun _ => forall_congr' fun f =>
        forall_congr' fun z => not_congr (ih ((d.keep h f).real h z))

theorem matrix (h : K.Works) (p : Low) (g : K.Good (Gate.matrix p).depth t a) :
    K.Proves (Gate.matrix p) t a ↔ L.view.low L.view.upper a p :=
  (truth h _ g).trans (Gate.matrix_iff L.view p a)

#print axioms matrix
end GapStudy.Refutation.Circuit
