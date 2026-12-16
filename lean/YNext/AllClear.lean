import YNext.AllOrdered

/-! Transport the passive-position invariant through the entire
partial grid, including the join and the truncated final column. -/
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

theorem restore_spare (l : p.src≤j) (u : j≤p.last)
    (q : x≤p.room (b+1) (p.new (b+1) j))
    (a : Spare (p.dstShape (p.new (b+1) j)) p.depth x)
    (c : j=p.src → p.point (p.dstShape (p.edge b))≤x) :
    ∃ y, y≤p.limit j ∧ Spare (p.srcShape j) p.depth y ∧
      (j=p.src → p.point (p.srcShape p.src)≤y) ∧ x=p.moved (b+1) j y := by
  have s := p.spare_at u q a
  have pre : ∀ i, i<p.depth → 0<p.add (b+1) j i → p.cut i=p.srcShape j i →
      guard (p.after (b+1) j) i≤x := by
    intro i _ h f
    rcases l.eq_or_lt with e|e
    · subst j
      have z := c rfl
      rw [←p.overlap,p.actual p.sl] at z
      refine le_trans (tip_mon (show i+1≤p.layer from (p.add_pos h).1)) ?_
      refine le_trans ?_ z
      unfold point alpha tip pt A B;omega
    exact ((p.bump_lt h e).ne f).elim
  obtain ⟨y,k,m⟩ := (p.stable _ _).pull s pre
  have e : p.moved (b+1) j y=x := m
  rw [p.ports u,←e] at q
  refine ⟨_,(p.moved _ _).strict.le_iff_le.mp q,k,?_,e.symm⟩
  intro z;subst j
  have t := c rfl
  rw [←p.root_point,←e] at t
  exact (p.moved _ _).strict.le_iff_le.mp t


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


theorem old_clear (l : y≤N₀) (q : i≤p.room b y) (h : Spare (p.dstShape y) p.depth i)
    (e : line W (Z y i)=line V (G y i)) : Calm W Z p.dstShape p.depth y (Z y i) := by
  have a := s.prev.draw.clear (Nat.lt_succ_of_le l) q h
  unfold Calm at *
  rw [e,s.first,←s.prev.first]
  rcases a with a|a|⟨x,t,w,c,r⟩
  · exact .inl a
  · exact .inr (.inl a)
  exact .inr (.inr ⟨x,t,w,c,by rw [kept (w.trans_le l)];exact r⟩)

theorem lifted_clear (l : p.src≤j) (u : j≤p.last) (q : i≤p.limit j)
    (h : Spare (p.srcShape j) p.depth i) (e : j=p.src → P₀≤ i) :
    Calm W Z p.dstShape p.depth (E j) (Z (E j) (T₁ j i)) := by
  have v := s.input.sheet.clear (Nat.lt_succ_of_le u) q h
  obtain ⟨a,z⟩ := s.in_zone l u q e
  have step : (line W ((K).φ (F j i))).pivot=(K).φ (line X (F j i)).pivot :=
    Exact.forward_pivot s.stage a z
  rw [s.mark q]
  unfold Calm
  rcases v with g|g|⟨x,t,c,f,r⟩
  · exact .inl (Exact.forward_thin s.stage a z g)
  · right;left
    rw [step,s.first]
    have m : (line X (F j i)).pivot<(K).A :=
      g.trans_le (by change _≤(active X).minPt;rw [s.input.start];exact s.input.base_le p.sl.le)
    rw [s.stage.old _ m]
    exact g
  right;right
  have lt := c.trans_le u
  have w : t≤p.limit x := by rw [p.cut_old lt];exact f.limit
  refine ⟨E x,T₁ x t,p.new_lt c _,?_,?_⟩
  · rw [p.actual lt]
    exact (p.stable _ _).push f
  rw [step,s.mark w]
  exact congrArg (K).φ r

theorem clear (l : y≤L) (q : t≤p.room (b+1) y) (h : Spare (p.dstShape y) p.depth t) :
    Calm W Z p.dstShape p.depth y (Z y t) := by
  rcases lt_or_ge y N₀ with v|v
  · rw [from_old v] at q
    exact s.old_clear v.le q h (s.line_old v q h.pos)
  obtain ⟨j,z,r,rfl⟩ := p.cover v l
  by_cases a : j=p.src ∧ t<P₁
  · obtain ⟨rfl,c⟩ := a
    rw [p.overlap] at h ⊢
    exact s.old_clear le_rfl (by rw [p.last_new];omega) h (s.line_seam c h.pos)
  obtain ⟨i,w,f,e,rfl⟩ := p.restore_spare z r q h (by
    intro e;exact le_of_not_gt (fun g => a ⟨e,g⟩))
  exact s.lifted_clear z r w f e

#print axioms clear
end Pass
end Deal
end YNext.Tower
