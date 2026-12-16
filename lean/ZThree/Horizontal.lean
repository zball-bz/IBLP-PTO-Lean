import ZThree.ChangeLast

/-! Horizontal reflection. Below the lower stage, every matched
label and every entire ray map are fixed. -/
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
variable {ψ : Query} {S T : Space D}

structure Horizontal (t : History.TrueArithmetic M) (x y d s : Obj D) : Prop where
  same : sheet s=sheet d
  endpoint : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    pos d i=y → pos s i=x
  fixes : ∀ i, Arith.Moves.on (digits D t) (sheet d) i →
    before (pos d i) x → pos s i=pos d i
  head : ∀ i, Arith.Moves.on (digits D t) (sheet d) i → hot (digits D t) (sheet d) i →
    before (J d i) x → J s i=J d i
  ray : ∀ i j, Ray (digits D t) (sheet d) 0 i j →
    before (rayAt d i j) x → rayAt s i j=rayAt d i j

def LongOption (v : Generic W K P) (G : Obj D) (θ ψ : Query) (c : Obj D) :=
  (c=ordinal K ∧ v.Enough G θ [ψ]) ∨
    ∃ S T, c=ordinal S ∧ S < T ∧ Workspace v (ordinal T) ∧
      v.mirror G θ ψ S T id (tag D 1)

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Cert.horizontal (q : Cert v G θ (ordinal T) i d) (p : Plays t H v θ)
    (f : Answers t v G θ ψ) (u : W.has (ordinal T)) (l : S < T)
    (z : v.position (ordinal S)) (m : v.mirror G θ ψ S T id i) :
    ∃ w, Cert v G θ (ordinal S) i w ∧ Horizontal t (ordinal S) (ordinal T) d w := by
  obtain ⟨g,e,h⟩ := Branch.horizontal (Space.le_refl _) l z (q.basis u).selected m
  obtain ⟨w,r,a⟩ := q.reflect p f e u (Scope.down u (ordinal_lt.mpr l)) z.allowed
  have k (x : Obj D) (d : before x (ordinal S)) : At g x x :=
    h.read.mpr ⟨(level_order _ _).mpr d,rfl⟩
  exact ⟨w,r,a.same,fun _ i => (a.flags _ i).mpr,
    fun _ i l => a.pin _ i _ (k _ l),fun _ i j l => a.line _ i j _ (k _ l),
    fun _ _ i l => a.ray _ _ i _ (k _ l)⟩

theorem Cert.subcritical (q : Cert v G θ (ordinal K) i d) (p : Plays t H v θ)
    (f : Answers t v G θ ψ) (e : v.Enough G θ [ψ]) :
    ∃ S, S < K ∧ Cert v G θ (ordinal S) i (rebase (ordinal K) (ordinal S) d) := by
  have u := H.force.data.first.1
  have w := q.literal p u
  
  have k := (before_ordinal _ _).mp w.before
  have l : Inside K (lowerSet (display (ordinal K) d)) :=
    lower_owned (W:=.atLimit K H.force.data.toWorking.is_limit) k
  have a := H.force.data.toWorking.countable_below l
  have b : Sub (lowerSet (display (ordinal K) d)) (level K) :=
    fun _ m => (level_order _ _).mpr (trans ((lower_iff _ _).mp m) w.before)
  obtain ⟨S,_,r,j,z,m⟩ := e.cofinal H (lower_owned w.owned) a b
  obtain ⟨s,c,y⟩ := q.horizontal p f u r z (m ψ (.head _) i q.index)
  have g := q.paint p u
  have d' := g.base.changed (ordinal K) (ordinal S)
  have target := c.paint p (Scope.down u (ordinal_lt.mpr r))
  have w' := (w.visible p).board
  have ab (x : Obj D) (l : before x (display (ordinal K) d)) : before x (ordinal S) :=
    (level_order _ _).mp (j _ ((lower_iff _ _).mpr l))
  have eq : s=rebase (ordinal K) (ordinal S) d := by
    refine target.base.det d' H (c.owned H (Scope.down u (ordinal_lt.mpr r)))
      (rebase_owned H u (Scope.down u (ordinal_lt.mpr r)) (q.owned H u))
      (by erw [rebase_sheet];exact y.same) ?_ ?_
    · intro i h
      erw [y.same] at h
      have v := w'.pos_lt (i:=i) (by erw [rebase_sheet];exact h)
      erw [g.base.relabel (ordinal K) (ordinal S) h]
      by_cases l : pos d i=ordinal K
      · erw [l,replaced];exact y.endpoint _ h l
      erw [retained l]
      erw [g.base.relabel (ordinal K) (top D) h,retained l] at v
      exact y.fixes i h (ab _ v)
    intro i a l
    erw [y.same] at a l
    erw [rebase_J]
    refine y.head i a l (ab _ ?_)
    erw [←rebase_J (s:=ordinal K) (u:=top D)]
    exact w'.map_lt (by erw [rebase_sheet];exact a) (by erw [rebase_sheet];exact l)
  exact ⟨S,r,eq ▸ c⟩

#print axioms Cert.subcritical
end GapStudy.ThreeSort.Local.Obj.Lab
