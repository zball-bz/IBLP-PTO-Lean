import YNext.AllClear

/-! Split the copied parent function into retained and shifted
vertices. The incomplete column can donate any of its visible arrows
without changing their earlier source names. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

open OneY OneY.RootGeometry OneY.PairPTO.Native
variable {M N : Mountains} {F G J : Grid} {d : ℕ}

namespace Deal
variable (p : Deal)


theorem dispatch (v : l≤p.depth) (u : y≤p.edge (b+1))
    (a : beta (p.dstShape y) l t≤p.room (b+1) y)
    (e : Par p.next l t y x) :
    (y≤p.edge b ∧ beta (p.dstShape y) l t≤p.room b y) ∨
    (∃ j i, p.src≤j ∧ j≤p.last ∧ y=p.new (b+1) j ∧ x=p.new (b+1) i ∧
       (j=p.src → ¬p.prior l t) ∧ (j=p.last → p.prior l t) ∧
       Par p.old l (p.back (b+1) j l t) j i) := by
  by_cases h : y≤p.edge b ∧ beta (p.dstShape y) l t≤p.room b y
  · exact .inl h
  have d := le_of_not_gt fun w => h ⟨w.le,by rwa [Pass.from_old w] at a⟩
  obtain ⟨j,w,z,rfl⟩ := p.cover d u
  have c : j=p.src → ¬p.prior l t := by
    intro q
    subst j;rw [p.overlap] at h e
    exact fun q => h ⟨le_rfl,(p.visible_new v b e).mpr q⟩
  have endAt : j=p.last → p.prior l t := by
    intro q
    subst j;rw [p.last_at] at a e
    exact (p.visible_new v _ e).mp a
  unfold Par at e
  rw [p.parent w z c endAt] at e
  obtain ⟨i,g,r⟩ := Option.map_eq_some_iff.mp e
  exact .inr ⟨j,i,w,z,rfl,r.symm,c,endAt,g⟩


variable {p : Deal}
namespace Pass
variable (s : Pass p X F G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N₀" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T₁" => p.moved (b+1)
local notation "Z" => grid p X b F G
local notation "P₀" => p.point (p.srcShape p.src)
local notation "P₁" => p.point (p.dstShape (p.edge b))
include s

omit s in
theorem reuses (l : y≤N₀) (q : i≤p.room b y) : Z y i=G y i := by
  rcases l.eq_or_lt with e|e
  · subst y
    rw [p.last_new] at q
    exact lent (by have:=p.point_pos (p.dstShape N₀);omega)
  rw [kept e]

theorem reuses_row (l : y≤N₀) (q : i≤p.room b y) (a : 0< i) :
    line W (Z y i)=line V (G y i) := by
  rw [reuses l q]
  have t := Nat.lt_succ_of_le l
  exact lineInitial s.prior (s.prev.draw.below t q) ((s.prev.draw.col t).pos a q)

theorem prior_arrow (u : y≤N₀) (v : x<y) (a : Flows (p.dstShape x) (p.dstShape y) l)
    (pos : 0<t) (q : pt (p.dstShape y) l t≤p.room b y)
    (w : Arrow V (G x) (G y) (p.dstShape x) (p.dstShape y) l t) :
    Arrow W (Z x) (Z y) (p.dstShape x) (p.dstShape y) l t := by
  unfold Arrow Vertical at w ⊢
  rw [Function.comp_apply,a.after] at w ⊢
  rw [s.reuses_row u q (by unfold pt;omega),kept (v.trans_le u)]
  refine Band.Face.congr w (fun _ _ => rfl) ?_
  intro i m
  have d := (crossing (p.dstShape x) (p.dstShape y) l).lt m
  rw [a.after] at d
  exact reuses u (d.le.trans q)

theorem before (v : l≤p.depth) (u : y≤N₀)
    (a : beta (p.dstShape y) l t≤p.room b y) (e : Par p.next l t y x) :
    Ports W Z p.dstShape x y l t := by
  have r := Nat.lt_succ_of_le u
  have f := (p.next_good _).flow v r e
  obtain ⟨α,β⟩ := s.prev.draw.read v r a e
  have c : alpha (p.dstShape y) l t ≤ p.room b y := by
    rw [beta_eq] at a;exact (Nat.le_succ _).trans a
  exact ⟨s.prior_arrow u e.lt f (t:=A t) (by unfold A;omega) c α,
    s.prior_arrow u e.lt f (B_pos _) a β⟩

end Pass
end Deal
end YNext.Tower
