import YNext.MultiReturn

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}
variable {x y z : Y→B.N} {u v w : Y→B.O}
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}
open Arith.Moves.Siblings
open Hull (Core Low Rich)
variable {δ : Hull.Gate B} {b : Fin (m+1)} {A C : Key B} {d₀ : ℕ}


omit [Dimension B] in
section
theorem arith_nxt {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.nxt B.A (u0 y)) :=
  unary (F:=Arith.Moves.nxt) @Arith.Moves.nxt_def h0

theorem arith_twoRow {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.twoRow B.A (u0 y)) :=
  unary (F:=Arith.Moves.twoRow) @Arith.Moves.twoRow_def h0

theorem arith_paired {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.paired B.A (u0 y)) :=
  unary (F:=Arith.Moves.paired) @Arith.Moves.paired_def h0

theorem arith_blank {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Number B Γ (fun y => Arith.Moves.blank B.A (u0 y)) :=
  unary (F:=Arith.Moves.blank) @Arith.Moves.blank_def h0

theorem arith_append {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.append B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.append) @Arith.Moves.append_def h0 h1

theorem arith_two {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.two B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.two) @Arith.Moves.two_def h0 h1

theorem arith_prev {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.prev B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.prev) @Arith.Moves.prev_def h0 h1

theorem arith_threeRow {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.threeRow B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.threeRow) @Arith.Moves.threeRow_def h0 h1

theorem arith_row {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.row B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.row) @Arith.Moves.row_def h0 h1

theorem arith_nth {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.nth B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.nth) @Arith.Moves.nth_def h0 h1

theorem arith_flag {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Number B Γ (fun y => Arith.Moves.flag B.A (u0 y) (u1 y)) :=
  binary (F:=Arith.Moves.flag) @Arith.Moves.flag_def h0 h1

theorem arith_three {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.three B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.three) @Arith.Moves.three_def h0 h1 h2

theorem arith_mate {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.mate B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.mate) @Arith.Moves.mate_def h0 h1 h2

theorem arith_block {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.block B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.block) @Arith.Moves.block_def h0 h1 h2

theorem arith_highThree {u0 u1 u2 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) :
    Number B Γ (fun y => Arith.Moves.highThree B.A (u0 y) (u1 y) (u2 y)) :=
  operation3 (F:=Arith.Moves.highThree) @Arith.Moves.highThree_def h0 h1 h2

theorem arith_PairRow {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.PairRow B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.PairRow) @Arith.Moves.PairRow_def h0

theorem arith_Literal {u0 : Y→B.N}
    (h0 : Number B Γ u0) :
    Def B.H Γ (fun y => Arith.Moves.Literal B.A (u0 y)) :=
  predicate1 (F:=Arith.Moves.Literal) @Arith.Moves.Literal_def h0

theorem arith_Triple {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Triple B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Triple) @Arith.Moves.Triple_def h0 h1

theorem arith_Silent {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Silent B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Silent) @Arith.Moves.Silent_def h0 h1

theorem arith_Tack {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Tack B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Tack) @Arith.Moves.Tack_def h0 h1

theorem arith_Usual {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Usual B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Usual) @Arith.Moves.Usual_def h0 h1

theorem arith_Duet {u0 u1 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) :
    Def B.H Γ (fun y => Arith.Moves.Duet B.A (u0 y) (u1 y)) :=
  predicate2 (F:=Arith.Moves.Duet) @Arith.Moves.Duet_def h0 h1

theorem arith_Previous {u0 u1 u2 u3 : Y→B.N}
    (h0 : Number B Γ u0) (h1 : Number B Γ u1) (h2 : Number B Γ u2) (h3 : Number B Γ u3) :
    Def B.H Γ (fun y => Arith.Moves.Previous B.A (u0 y) (u1 y) (u2 y) (u3 y)) :=
  predicate4 (F:=Arith.Moves.Previous) @Arith.Moves.Previous_def h0 h1 h2 h3
theorem arith_rows (d : ℕ) (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => rows d B.A (x z) (y z)) :=
  binary (F:=rows d) (rows_def d) p q

theorem arith_cluster (d : ℕ) (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => cluster d B.A (x z) (y z)) :=
  binary (F:=cluster d) (cluster_def d) p q

theorem arith_control (d : ℕ) (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => control d B.A (x z) (y z)) :=
  binary (F:=control d) (control_def d) p q

theorem arith_Plant (d : ℕ) (p : Number B Γ x) (q : Number B Γ y) :
    Def B.H Γ (fun z => Plant d B.A (x z) (y z)) :=
  predicate2 (F:=Plant d) (@Plant_def d) p q

end
def KeptBlock (m : ℕ) (s : B.O) (r j : B.N) (d : B.O) :=
  Previous B.A (sheet s) r j (sheet d) ∧
    ∀ i, listed s i →
      stamp m d (prev B.A (block B.A (sheet s) r j) i)=stamp m s i

theorem view_KeptBlock (m : ℕ) (h : Object B Γ u) (p : Number B Γ x)
    (q : Number B Γ y) (l : Object B Γ v) :
    Def B.H Γ (fun z => KeptBlock m (u z) (x z) (y z) (v z)) := by
  unfold KeptBlock
  vector_form

theorem first_block (s : B.O) (r : B.N) (m : ℕ) : KeptBlock m s r 0 s :=
  ⟨.inl ⟨rfl,rfl⟩,fun _ _ => by rw [prev_zero]⟩

theorem next_block (a : Use m s (block B.A (sheet s) r j) g d) :
    KeptBlock m s r (j+1) d :=
  ⟨.inr ⟨j,rfl,a.reply⟩,fun _ h => by rw [prev_next];exact a.old _ h⟩

def Provided (T : Case.Table B) (R : Table B (m+1)) (s : B.O) (r : B.N) :=
  ∀ j d, KeptBlock m s r j d → Clear T R d →
    Gate B.A (block B.A (sheet s) r j) (sheet s) → ∃ g, Call R s (block B.A (sheet s) r j) g

theorem Clear.blocks (a : Clear T R s) (z : Game T R) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) (e : 0<pivot B.A r) :
    ∀ j, ∃ d, KeptBlock m s r j d ∧ Clear T R d := by
  have b : Numeric (fun j => ∃ d, KeptBlock m s r j d ∧ Clear T R d) := by
    apply z.numeric
    intro Y Γ x p q
    vector_game
  apply Case.walk _ b
  · exact ⟨s,first_block ..,a⟩
  rintro j ⟨d,t,w⟩
  obtain ⟨g,c⟩ := u j d t w (h.gate a.1.live e j)
  obtain ⟨d',p,q⟩ := a.play c
  rw [←add_one]
  exact ⟨d',next_block p,q⟩

theorem Clear.single (a : Clear T R s) (z : Game T R) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) :
    T.good (append B.A (raw B.A (sheet s)) r) := by
  apply T.rule_all
  intro i
  rcases (zero_bound B.A (pivot B.A r)).eq_or_lt with l|l
  · rw [zero_row B.A _ _ _ l.symm,a.1.live.2.2.canonical]
    exact a.good
  obtain ⟨j,k,v⟩ := one_of_blocks B.A (sheet s) r i
  obtain ⟨d,h₀,p⟩ := a.blocks z h u l j
  rw [v,←h₀.1.table a.1.live]
  exact T.take p.1.live.2.2.canonical p.good k

#print axioms Clear.single
end
end YNext.Inside.Language.Multi
