import ZThree.BlueEdges

/-! The first edge of a transported interval always has the
same formula for its composite. Below the cut this is the
promised whole graph; above it this is the literal first segment
of the old map. -/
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

namespace Travel
variable (p : Travel t v d k w)
include p

theorem fixed_pos (h : Arith.Moves.on A (sheet d) n) (l : n < base A k) :
    pos w n=pos d n := by
  have u := p.points n h
  rwa [p.numeric.gate.old l] at u

theorem head_graph (h : Arith.Moves.on A (sheet d) n) (z : hot A (sheet d) n) :
    let m := part A k (sheet d) (sheet w) (Arith.Moves.e A (sheet d) n) 1
    Ray A (sheet w) 0 m (Arith.Moves.φ A k n) ∧
      rayAt w m (Arith.Moves.φ A k n)=trim (pos w m) (J d n) := by
  dsimp only
  have a := p.numeric
  have r := a.src.1.link _ h z
  rcases lt_or_ge n (Arith.Moves.P A k) with l|l
  · have b := a.gate.hotBelow a.src.1 h z l
    have q := a.partFirst r.source.right ((zero_bound _ _).trans_lt r.source.lt) b.1
    have y : Ray A (sheet w) (rho A (sheet d) n) (Arith.Moves.e A (sheet d) n)
        (Arith.Moves.φ A k n) := a.track.low.relay _ h l z
    erw [q,p.fixed_pos r.source.right b.1,(p.entry.relay _ h z).toSegment.trim_self]
    exact ⟨y.relax (zero_bound _ _),p.rejoin _ h l z⟩
  have t := a.firstHot h l z
  have e := a.center l (a.src.1.stem.bounded _ h) (zero_bound _ _)
  erw [add_zero,zero_add,a.toSide h l z] at e
  have u := (p.columns n h l z _ (zero_bound _ _)).2
  erw [add_zero,zero_add,a.toSide h l z] at u
  have f := (a.track.icon h).marked
  have m := Ray.one f t (zero_bound _ _) e
  exact ⟨m,(p.exit.base.one_ray m e).trans (u t).2⟩

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem fixed_graph (H : Gauge W K P G) (h : Ray A (sheet d) m m n) (l : m < base A k) :
    rayAt w m (Arith.Moves.φ A k n)=rayAt d m n := by
  let R := fun (d w b : Obj D) (n : (A).N) => ∀ m, Ray A (sheet d) m m n →
    m < base A (digit b) → rayAt w m (Arith.Moves.φ A (digit b) n)=rayAt d m n
  have q := numeric3 t H (Q:=R) p.old p.present (Scope.down H.numbers.omega (nat_mem D k))
    (by unfold R;lab_form)
  dsimp only [R] at q
  erw [digit_num D k] at q
  refine q ?_ n m h l
  intro b ih y r f
  obtain ⟨a,z,_⟩ := r.active
  have d' := p.numeric.src.1.link _ a z
  obtain ⟨v,u⟩ := p.head_graph a z
  rcases r.cases p.numeric.src.1 with e|⟨_,j⟩
  · subst y
    have k := d'.source.right
    have m := p.numeric.partFirst k ((zero_bound _ _).trans_lt d'.source.lt) f
    erw [m,p.fixed_pos k f,(p.entry.relay _ a z).toSegment.trim_self] at u
    exact u.trans (p.entry.base.sole a z).symm
  have b' := p.numeric.partAfter d'.source
  have s := p.numeric.fixedRay j f
  have x := ih _ d'.pLt _ j f
  have m := p.exit.ray_out s b'
  erw [←b'.qeq] at s
  erw [p.exit.base.join H p.present s v,u,b'.qeq,chain_initial _ m,x]
  exact (p.entry.base.more_ray a z j).symm

end Travel
#print axioms Travel.fixed_graph
end GapStudy.ThreeSort.Local.Obj.Lab
