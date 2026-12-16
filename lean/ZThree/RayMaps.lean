import ZThree.RayLaws

/-! A possibly open ray is an initial partial map with the
expected value at its entering position. Every closed ray is
total on the specified domain, even when it contains several
proper partial maps. -/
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

theorem Paint.ray_out (p : Paint t v d) (h : Ray A (sheet d) l y₀ b₀)
    (e : edge A (sheet d) b₀ j₀) : Limited (pos d j₀) (rayAt d y₀ b₀) := by
  have r := p.given _ _ e h.active.2.1
  intro x y m
  by_cases z : Arith.Moves.e A (sheet d) b₀=y₀
  · rw [p.base.one_ray h z] at m
    exact r.bound m
  rw [p.base.long_ray h z] at m
  obtain ⟨_,_,q⟩ := at_chain.mp m
  exact r.bound q

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem Paint.maps (p : Paint t v d) (H : Gauge W K P G) (q : W.has d)
    (h : Ray A (sheet d) l m n) :
    Segment (pos d m) (rayAt d m n) ∧
      At (rayAt d m n) (pos d (Arith.Moves.q A (sheet d) m)) (pos d n) := by
  have y : ∀ j i, Ray A (sheet d) 0 i j → Segment (pos d i) (rayAt d i j) ∧
      At (rayAt d i j) (pos d (Arith.Moves.q A (sheet d) i)) (pos d j) := by
    refine numeric1 t H (Q:=fun d j => ∀ i, Ray A (sheet d) 0 i j →
      Segment (pos d i) (rayAt d i j) ∧
        At (rayAt d i j) (pos d (Arith.Moves.q A (sheet d) i)) (pos d j)) q ?_ ?_
    · lab_form
    intro j ih i k
    have f := p.relay _ k.active.1 k.active.2.1
    have g := p.base.live.1.link _ k.active.1 k.active.2.1
    by_cases u : Arith.Moves.e A (sheet d) j=i
    · subst i
      erw [p.base.sole k.active.1 k.active.2.1,g.source.qeq]
      exact ⟨f.toSegment,f.first⟩
    have a := ih _ g.pLt _ ((k.cases p.base.live.1).resolve_left u).2
    erw [p.base.long_ray k u]
    exact ⟨a.1.join f.toSegment,at_chain.mpr ⟨_,a.2,f.first⟩⟩
  exact y _ _ (h.relax (zero_bound _ _))

theorem Paint.total (p : Paint t v d) (H : Gauge W K P G) (q : W.has d)
    (h : Ray A (sheet d) m m n) : Total (pos d m) (rayAt d m n) := by
  have r := p.base.live.1
  have y : ∀ j i, Ray A (sheet d) i i j → Total (pos d i) (rayAt d i j) := by
    refine numeric1 t H (Q:=fun d j => ∀ i, Ray A (sheet d) i i j →
      Total (pos d i) (rayAt d i j)) q ?_ ?_
    · lab_form
    intro j ih i k
    have b := r.link _ k.active.1 k.active.2.1
    have u := b.stack
    have f : Total (pos d (rho A (sheet d) j)) (rayAt d (rho A (sheet d) j) j) :=
      ⟨(p.maps H q u).1,p.full _ k.active.1 k.active.2.1⟩
    rcases k.active.2.2.eq_or_lt with e|l
    · rw [e];exact f
    have v := k.split r u l
    have w := u.incoming r
    have m := b.dest r
    have z := ih _ (w.lt.trans m.2.2.2.2) _ v
    rw [p.base.join H q v u]
    exact z.join f (p.ray_out v w)
  exact y n m h

#print axioms Paint.maps
#print axioms Paint.total
end GapStudy.ThreeSort.Local.Obj.Lab
