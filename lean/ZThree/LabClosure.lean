import ZThree.LabFinite

/-! A board inside a limit stage is exactly a board whose active
positions and edge maps lie in that stage. Ray values are forced
by their equations and are automatically in that stage. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h : Obj D}

variable {S : Space D}

theorem Body.fields (p : Body d) :
    before (labels d) d ∧ before (arrows d) d ∧ before (rays d) d := by
  have v := (before_pair (natObj D (sheet d)) (pair (labels d) (pair (arrows d) (rays d)))).2
  change before (pair (labels d) (pair (arrows d) (rays d)))
    (board D (sheet d) (labels d) (arrows d) (rays d)) at v
  have q : before (pair (labels d) (pair (arrows d) (rays d))) d :=
    Eq.mpr (congrArg (before _) p) v
  have h := trans (before_pair _ _).2 q
  exact ⟨trans (before_pair _ _).1 q,trans (before_pair _ _).1 h,trans (before_pair _ _).2 h⟩

theorem within_table {f : M.N → Obj D} {L : M.N → Prop}
    (H : Gauge W K P G) (q : W.has (ordinal S)) (l : Limit S) (o : counts D < S)
    (p : W.has g) (m : Writes (natObj D) L f g)
    (n : (A).N) (b : ∀ i : (A).N, L i → i ≤ n) (e : ∀ i, L i → Inside S (f i)) :
    Inside S g := by
  refine finite_in_stage H.numbers q l o p ?_ (finite_table t H.numbers p m b)
  intro z v
  obtain ⟨i,h,rfl⟩ := (m _).mp v
  exact (mem_level _ _).mpr (in_pair l ((nat_inside D i).up o.1) (e i h))

variable {t} {i j : (digits D t).N}

theorem Board.pos_lt (e : Board t d) (q : Arith.Moves.on A (sheet d) i) :
    before (pos d i) d := trans (Writes.entry e.labels q).bounds.2 e.body.fields.1

theorem Board.map_lt (e : Board t d) (q : Arith.Moves.on A (sheet d) i)
    (h : hot A (sheet d) i) :
    before (J d i) d := trans (Writes.entry e.arrows (i:=i) ⟨q,h⟩).bounds.2 e.body.fields.2.1

theorem Board.ray_lt (e : Board t d) (q : Ray A (sheet d) 0 i j) :
    before (rayAt d i j) d :=
  trans (Writes.entry e.rays (i:=(i,j)) q).bounds.2 e.body.fields.2.2

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Board.ray_in (r : Board t d) (H : Gauge W K P G)
    (q : W.has (ordinal S)) (l : Limit S) (p : W.has d)
    (k : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i → Inside S (J d i)) :
    ∀ j i, Ray A (sheet d) 0 i j → Inside S (rayAt d i j) := by
  have h : ∀ j i, Ray A (sheet d) 0 i j → before (rayAt d i j) (ordinal S) := by
    refine numeric2 t H (Q:=fun d a j => ∀ i, Ray A (sheet d) 0 i j →
      before (rayAt d i j) a) p q ?_ ?_
    · lab_form
    intro j ih i y
    have c := k _ y.active.1 y.active.2.1
    have z := r.computed _ _ y
    apply (before_ordinal _ _).mpr
    by_cases b : Arith.Moves.e A (sheet d) j=i
    · rw [z.1 b];exact c
    rw [z.2 b]
    have u := r.live.1.link j y.active.1 y.active.2.1
    exact chain_inside l ((before_ordinal _ _).mp
      (ih _ u.pLt _ ((y.cases r.live.1).resolve_left b).2)) c
  exact fun _ _ m => (before_ordinal _ _).mp (h _ _ m)

#print axioms Board.ray_in

theorem Board.inside (r : Board t d) (H : Gauge W K P G)
    (q : W.has (ordinal S)) (l : Limit S) (o : counts D < S) (p : W.has d)
    (a : ∀ i, Arith.Moves.on A (sheet d) i → Inside S (pos d i))
    (k : ∀ i, Arith.Moves.on A (sheet d) i → hot A (sheet d) i → Inside S (J d i)) :
    Inside S d := by
  let n := Arith.size A (raw A (sheet d))
  have b := r.live.1.stem.bounded
  have m := r.body.fields
  have f := within_table t H q l o (Scope.lower p m.1) r.labels n b a
  have g := within_table t H q l o (Scope.lower p m.2.1) r.arrows n
    (fun i v => b _ v.1) (fun i v => k i v.1 v.2)
  have u := Scope.lower p m.2.2
  have e : FiniteIn W (Lab.rays d) := by
    refine finite_rectangle t H.numbers u (n:=n)
      (L:=fun ij => Ray A (sheet d) 0 ij.1 ij.2)
      (f:=fun ij => rayAt d ij.1 ij.2) r.rays ?_
    exact fun _ v => ⟨b _ (v.info r.live.1).1,b _ v.active.1⟩
  have c : Inside S (Lab.rays d) := by
    refine finite_in_stage H.numbers q l o u ?_ e
    intro z y
    obtain ⟨⟨i,j⟩,v,rfl⟩ := (r.rays _).mp y
    have w := r.ray_in H q l p k j i v
    exact (mem_level _ _).mpr (in_pair l
      (in_pair l ((nat_inside D _).up o.1) ((nat_inside D _).up o.1)) w)
  exact Eq.mpr (congrArg (Inside S) r.body) (board_in l o f g c)

#print axioms Board.inside
end GapStudy.ThreeSort.Local.Obj.Lab
