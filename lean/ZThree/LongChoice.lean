import ZThree.Horizontal

/-! The two ways to replace the last blue slot of a three-point
row. At the critical position, first compress and then raise.
Higher up, first raise and then reflect at slot one. -/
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
variable {v : Generic W K P} {θ : Query} {c r : Obj D}
    {i₀ j₀ k m n l b₀ y₀ x₀ : (digits D t).N}

open Terms
variable {ψ : Query} {β : Obj D} {o : (digits D t).N}

structure Boost (t : History.TrueArithmetic M) (d s c : Obj D) (o : M.N) : Prop where
  code : sheet s=raise (digits D t) (sheet d) (tip (digits D t) (sheet d)) o
  final : tip (digits D t) (sheet s)=tip (digits D t) (sheet d)
  last : pos s (tip (digits D t) (sheet s))=c
  pins : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → i < tip (digits D t) (sheet d) →
    before (pos d i) c → pos s i=pos d i
  rays : ∀ i j, Ray (digits D t) (sheet d) 0 i j → j < tip (digits D t) (sheet d) →
    before (rayAt d i j) c → rayAt s i j=rayAt d i j

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Moved.before_ray (b : Moved t d s β o) (H : Gauge W K P G)
    (a : Board t d) (f : Board t s) (p : W.has d) (q : W.has s)
    (e : Ray A (sheet d) l m n) (k : n < tip A (sheet d)) :
    rayAt s m n=rayAt d m n :=
  (b.fold.recognized.shared.symm.ray a f H p q e (by erw [b.final];exact k)).symm

theorem raise_then_reflect {S T : Space D} (p : Plays t H v θ)
    (f : Answers t v G θ ψ) (q : Cert v G θ (ordinal S) (tag D 2) d)
    (h : W.has (ordinal S)) (x : pos d (tip A (sheet d))=ordinal S)
    (y : Arith.Moves.slot A (sheet d) (tip A (sheet d))=1)
    (b : S < T) (u : Workspace v (ordinal T))
    (l : v.mirror G θ ψ S T id (tag D 1)) (o : (A).N) :
    ∃ s, Cert v G θ (ordinal S) (tag D 1) s ∧ Boost t d s (ordinal S) o := by
  have m := q.basis h
  obtain ⟨w,k,r⟩ := q.promote p h u o (.inl
    ⟨fun e => (pos_one A).ne' (y.symm.trans e),by erw [x];exact earlier (ordinal_lt.mpr b)⟩)
  obtain ⟨s,c,a⟩ := k.horizontal p f u.present b m.selected l
  have g := (k.paint p u.present).base
  refine ⟨s,c,a.same.trans r.code,?_,?_,?_,?_⟩
  · erw [a.same];exact r.final
  · erw [a.same];exact a.endpoint _ g.live.1.stem.top r.pos
  · intro i z j v
    have l := j.trans_eq r.final.symm
    have i' := r.fold.numeric.inside z l.le
    have k := r.fold.positions _ i' l
    exact (a.fixes _ i' (k.symm ▸ v)).trans k
  intro i j z l v
  have m := l.trans_eq r.final.symm
  have e := r.before_ray H (q.paint p h).base g (q.owned H h) (k.owned H u.present) z l
  have z' := r.fold.numeric.common.agree.ray (q.paint p h).base.live.1 z m
  exact (a.ray _ _ z' (e.symm ▸ v)).trans e

#print axioms raise_then_reflect

theorem compress_then_raise (p : Plays t H v θ)
    (f : Answers t v G θ ψ) (q : Cert v G θ (ordinal K) (tag D 2) d)
    (x : pos d (tip A (sheet d))=ordinal K)
    (y : Arith.Moves.slot A (sheet d) (tip A (sheet d))=1)
    (m : v.Enough G θ [ψ]) (o : (A).N) :
    ∃ s, Cert v G θ (ordinal K) (tag D 1) s ∧ Boost t d s (ordinal K) o := by
  have h := H.force.data.first.1
  have t' := (q.paint p h).base
  obtain ⟨S,b,k⟩ := q.subcritical p f m
  have w := Scope.down h (ordinal_lt.mpr b)
  have a := t'.live.1.stem.top
  have loc := t'.relabel (ordinal K) (ordinal S) a
  erw [x,replaced] at loc
  obtain ⟨s,c,r⟩ := k.promote p w (q.basis h) o
    (.inl ⟨by erw [rebase_sheet,y];exact (pos_one A).ne',
      by erw [rebase_sheet,loc];exact earlier (ordinal_lt.mpr b)⟩)
  have j := r.final
  erw [rebase_sheet] at j
  refine ⟨s,c,?_,j,r.pos,?_,?_⟩
  · have e := r.code
    erw [rebase_sheet] at e
    exact e
  · intro i z l e
    have l' := l.trans_eq j.symm
    have z' := r.fold.recognized.below (m:=i) (by erw [rebase_sheet];exact z) l'
    erw [z',t'.relabel _ _ z,retained (show pos d i≠ordinal K from
      fun a => irrefl _ (a ▸ e))]
  intro i j z l _
  have e := r.before_ray (m:=i) (n:=j) (l:=0) H (k.paint p w).base
    (c.paint p h).base (k.owned H w) (c.owned H h)
    (by erw [rebase_sheet];exact z) (by erw [rebase_sheet];exact l)
  erw [e,rebase_ray]

theorem LongOption.boost (u : LongOption v G θ ψ c) (p : Plays t H v θ)
    (f : Answers t v G θ ψ) (q : Cert v G θ c (tag D 2) d)
    (h : W.has c) (x : pos d (tip A (sheet d))=c)
    (y : Arith.Moves.slot A (sheet d) (tip A (sheet d))=1) (o : (A).N) :
    ∃ s, Cert v G θ c (tag D 1) s ∧ Boost t d s c o := by
  rcases u with ⟨rfl,m⟩|⟨S,T,rfl,b,k,m⟩
  · exact compress_then_raise p f q x y m o
  exact raise_then_reflect p f q h x y b k m o

#print axioms LongOption.boost
end GapStudy.ThreeSort.Local.Obj.Lab
