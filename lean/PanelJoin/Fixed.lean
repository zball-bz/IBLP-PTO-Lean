import PanelJoin.Support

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


/-! Fixed-region equalities for the prefix receipt, including
the case in which the cut is exactly at its not-yet-appended row. -/
namespace Passage
variable (a0 : Passage t v d k w)
include a0

theorem fixed_pos (h : Arith.Moves.on A (sheet d) n) (b : n<base A k) :
    pos w n=pos d n := by
  have u := a0.points _ h
  rwa [a0.numeric.verified.old b] at u

theorem root_edge (e : Arith.Moves.P A k=nxt A (sheet d))
    (q : Arith.Moves.on A (sheet d) n) (h : hot A (sheet d) n) :
    edge A (sheet w) (Arith.Moves.φ A k (Arith.Moves.p A (sheet d) n))
      (Arith.Moves.e A (sheet d) n) := by
  have c := a0.numeric
  have b := c.src.1.link _ q h
  have l := (c.hotBelow n q h ((c.src.1.stem.below q).trans_eq e.symm)).1
  have j := c.single b.source
    (c.narrow b.source.right ((zero_bound _ _).trans_lt b.source.lt) l)
  rwa [c.verified.old l] at j

theorem low_graph (e : Arith.Moves.P A k=nxt A (sheet d))
    (q : Arith.Moves.on A (sheet d) n) (h : hot A (sheet d) n) :
    Ray A (sheet w) (rho A (sheet d) n) (Arith.Moves.e A (sheet d) n) (Arith.Moves.φ A k n) ∧
      rayAt w (Arith.Moves.e A (sheet d) n) (Arith.Moves.φ A k n)=J d n :=
  let b := (a0.numeric.src.1.stem.below q).trans_eq e.symm
  ⟨a0.numeric.small.relay n q b h,a0.rejoin n q b h⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]
theorem fixed_graph (H : Gauge W K P G) (h : Ray A (sheet d) m m n) (l : m<base A k) :
    rayAt w m (Arith.Moves.φ A k n)=rayAt d m n := by
  rcases a0.numeric.cap.eq_or_lt with e0|e0
  · let F := fun (d w b : Obj D) (n : (A).N) => ∀ m, Ray A (sheet d) m m n →
      m<base A (digit b) → rayAt w m (Arith.Moves.φ A (digit b) n)=rayAt d m n
    have q := numeric3 t H (Q:=F) a0.old a0.present (Scope.down H.numbers.omega (nat_mem D k))
      (by unfold F;lab_form)
    dsimp only [F] at q
    erw [digit_num D k] at q
    refine q ?_ n m h l
    intro b ih y r z
    obtain ⟨a,g,_⟩ := r.active
    have s' := a0.numeric.src.1
    have d' := s'.link _ a g
    obtain ⟨u,b1⟩ := a0.low_graph e0 a g
    rcases r.cases s' with j|⟨_,j⟩
    · subst y
      exact b1.trans (a0.entry.base.sole a g).symm
    have f := a0.root_edge e0 a g
    have p := a0.numeric.fixedRay j z
    erw [←f.qeq] at p
    erw [a0.exit.base.join H a0.present p u,b1,f.qeq,ih _ d'.pLt _ j z]
    exact (a0.entry.base.more_ray a g j).symm
  exact (a0.prior e0).fixed_graph H h l

theorem paid (H : Gauge W K P G) (h : Ray A (sheet d) m m n)
    (l : base A k≤m) (u : j₀≤midLen A k (sheet d) (sheet w) m)
    (a : Arith.Moves.slot A (sheet w) (part A k (sheet d) (sheet w) m (j₀+1))=0) :
    rayAt w (part A k (sheet d) (sheet w) m (j₀+1)) (Arith.Moves.φ A k n+j₀)=
      Branch.trim (pos w (part A k (sheet d) (sheet w) m (j₀+1))) (rayAt d m n) :=
  (a0.prior (a0.numeric.high h l)).carry (H:=H) h l u a

#print axioms fixed_graph
#print axioms paid
end Passage

end GapStudy.ThreeSort.Local.Obj.Lab
