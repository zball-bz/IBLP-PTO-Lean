import ZThree.CarryValues

/-! Entire composites, including their actual domains, move
across every boundary column of the newly inserted family. -/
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
variable [_root_.Countable M.R] [_root_.Countable M.F]
namespace Travel
variable (p : Travel t v d k w) (H : Gauge W K P G)
include p H

theorem carry (h : Ray A (sheet d) m m n) (l : base A k ≤ m)
    (s : j₀ ≤ midLen A k (sheet d) (sheet w) m)
    (a : Arith.Moves.slot A (sheet w) (part A k (sheet d) (sheet w) m (j₀+1))=0) :
    rayAt w (part A k (sheet d) (sheet w) m (j₀+1)) (Arith.Moves.φ A k n+j₀)=
      trim (pos w (part A k (sheet d) (sheet w) m (j₀+1))) (rayAt d m n) := by
  let R := fun (d w b : Obj D) (n : (A).N) =>
    ∀ m j, Ray A (sheet d) m m n → base A (digit b) ≤ m →
      j ≤ midLen A (digit b) (sheet d) (sheet w) m →
      Arith.Moves.slot A (sheet w) (part A (digit b) (sheet d) (sheet w) m (j+1))=0 →
      rayAt w (part A (digit b) (sheet d) (sheet w) m (j+1)) (Arith.Moves.φ A (digit b) n+j)=
        trim (pos w (part A (digit b) (sheet d) (sheet w) m (j+1))) (rayAt d m n)
  have q := numeric3 t H (Q:=R) p.old p.present (Scope.down H.numbers.omega (nat_mem D k))
    (by unfold R;lab_form)
  dsimp only [R] at q
  erw [digit_num D k] at q
  refine q ?_ n m j₀ h l s a
  intro b ih y j r f s' a'
  have g := p.numeric
  obtain ⟨u,v,_⟩ := r.active
  have e := g.src.1.link _ u v
  have z := g.rayWidth r f
  have len := g.rayPad r f
  have z' := s'.trans_eq len.symm
  have h := g.rayOn r f s'
  have k' := (g.rayPair r f s' a').1
  have head := ((p.columns _ u z.1 v j (s'.trans_eq z.2.symm)).2 k').2
  have ord := g.src.1.stem.bounded _ u
  rcases r.cases g.src.1 with m|⟨_,r'⟩
  · have eq := g.center z.1 ord z'
    erw [g.toSide u z.1 v,m] at eq head
    erw [←eq,p.exit.base.sole h k',head,eq,p.entry.base.one_ray r m]
  have x := g.rayWidth r' f
  have eq := g.piv z.1 ord z'
  erw [g.toSide u z.1 v,g.partEq e.source x.1 (s'.trans_eq x.2.symm)] at eq
  have w' := g.carryRay r' f s' a'
  erw [←eq] at w'
  erw [p.exit.base.more_ray h k' w',eq,ih _ e.pLt _ _ r' f s' a',head,
    g.toSide u z.1 v,p.entry.base.more_ray u v r']
  rcases s'.eq_or_lt with j'|j'
  · have l := len
    rw [g.hotPad u z.1 v] at l
    change midLen A k (sheet d) (sheet w) (Arith.Moves.e A (sheet d) b)=_ at l
    erw [j',Reply.partEnd,←l,Reply.partEnd,p.points _ e.source.right,
      (p.entry.relay b u v).toSegment.trim_self,trim_chain]
  have b' := Arith.Moves.succ_le.mpr j'
  have t' := p.column (H:=H) r' f ((zero_bound _ _).trans_lt (Arith.Moves.lt_succ.mpr le_rfl)) b'
  erw [g.partEq e.source x.1 (b'.trans_eq x.2.symm)]
  exact (p.entry.maps H p.old r').1.align t' _

end Travel
#print axioms Travel.carry

theorem Travel.carry_last (p : Travel t v d k w) (H : Gauge W K P G)
    (h : Ray A (sheet d) m m n) (l : base A k ≤ m) :
    rayAt w (Arith.Moves.φ A k m)
      (Arith.Moves.φ A k n+midLen A k (sheet d) (sheet w) m)=rayAt d m n := by
  have e := h.info p.numeric.src.1
  have z : Arith.Moves.slot A (sheet w)
      (part A k (sheet d) (sheet w) m (midLen A k (sheet d) (sheet w) m+1))=0 := by
    erw [Reply.partEnd,(p.numeric.track.icon e.1).slot,e.2.2.1]
  have c := p.carry (H:=H) h l le_rfl z
  erw [Reply.partEnd,p.points _ e.1,(p.entry.maps H p.old h).1.trim_self] at c
  exact c

theorem Travel.carry_first (p : Travel t v d k w) (H : Gauge W K P G)
    (h : Ray A (sheet d) m m n) :
    let y := part A k (sheet d) (sheet w) m 1
    rayAt w y (Arith.Moves.φ A k n)=trim (pos w y) (rayAt d m n) := by
  have e := h.info p.numeric.src.1
  dsimp only
  rcases lt_or_ge m (base A k) with l|l
  · erw [p.numeric.partFirst e.1 e.2.1 l,p.fixed_pos e.1 l,(p.entry.maps H p.old h).1.trim_self]
    exact p.fixed_graph H h l
  have z := (p.numeric.track.allLeg e.1 e.2.1).first e.2.2.1
  have t := p.carry (H:=H) h l (zero_bound _ _) (by erw [zero_add];exact z)
  erw [add_zero,zero_add] at t
  exact t

#print axioms Travel.carry_last
#print axioms Travel.carry_first
end GapStudy.ThreeSort.Local.Obj.Lab
