import ZThree.LabelRebase

/-! Re-evaluation of the endpoint leaves all computed ray
tables unchanged. A reverse substitution on active labels is
enough to recover the whole old record. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    {t : History.TrueArithmetic M}
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

variable {n : (digits D t).N} {a' b' : Obj D}

theorem Board.relabel (p : Board t d) (s u : Obj D) (q : Arith.Moves.on A (sheet d) n) :
    pos (rebase s u d) n=replaceAt s u (pos d n) := by
  erw [pos,getN,rebase_labels]
  exact (Writes.patch p.labels s u).value (nat_inj D) q

theorem Board.changed (p : Board t d) (s u : Obj D) : Board t (rebase s u d) := by
  refine ⟨body_board _,by rw [rebase_sheet];exact p.live,by rw [rebase_sheet];exact p.normal,
    ?_,?_,?_,?_⟩
  · unfold Positions
    rw [rebase_sheet,rebase_labels]
    exact (Writes.patch p.labels s u).same fun _ v => (p.relabel s u v).symm
  · unfold Heads
    rw [rebase_sheet,rebase_arrows]
    exact Writes.same p.arrows fun _ _ => (rebase_J _).symm
  · unfold Records
    rw [rebase_sheet,rebase_rays]
    exact Writes.same p.rays fun _ _ => (rebase_ray _ _).symm
  unfold Computed
  rw [rebase_sheet]
  intro i j h
  have a := p.computed i j h
  erw [rebase_ray,rebase_J,rebase_ray]
  exact a

theorem Board.back (p : Board t d) (q : ∀ i, Arith.Moves.on A (sheet d) i →
    replaceAt a' b' (replaceAt s u (pos d i))=pos d i) :
    rebase a' b' (rebase s u d)=d := by
  have y := (Writes.patch (Writes.patch p.labels s u) a' b').unique p.labels q
  unfold rebase
  rw [labels_board,arrows_board,rays_board,sheet_board,y]
  exact p.body.symm

theorem Board.unchanged (p : Board t d) (q : ∀ i, Arith.Moves.on A (sheet d) i → pos d i≠s) :
    rebase s u d=d := by
  have y := (Writes.patch p.labels s u).unique p.labels fun _ a => retained (q _ a)
  rw [rebase,y]
  exact p.body.symm

omit [OrderedBasis D] in
theorem roundtrip {x y z : Obj D} (p : x≠z) :
    replaceAt z y (replaceAt y z x)=x := by
  by_cases e : x=y
  · rw [e,replaced,replaced]
  rw [retained e,retained p]

theorem Board.recover (p : Board t d) (q : ∀ i, Arith.Moves.on A (sheet d) i →
    pos d i≠top D) (c : Obj D) : actualCode c (display c d)=d :=
  p.back fun _ m => roundtrip (q _ m)

theorem Board.encode (p : Board t d) (q : before d s) : display s (actualCode s d)=d :=
  p.back fun _ m => roundtrip
    (fun e => irrefl _ (e ▸ trans (p.pos_lt m) q))

#print axioms Board.changed
#print axioms Board.encode
end GapStudy.ThreeSort.Local.Obj.Lab
