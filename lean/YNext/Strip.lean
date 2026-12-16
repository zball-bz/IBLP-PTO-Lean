import YNext.Links

/-! Represent the truncated prefix of the next copy even when it
does not yet form a complete column. -/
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


structure Strip (p : Deal) (X : Diagram) (F G : Grid) (b : ℕ) : Prop where
  draw : Draw (expand X b) p.next G p.depth p.cap (p.edge b+1) (p.room b)
  fixed : ∀ j, j<p.src → G j=F j
  first : G 0=F 0
  last : ∀ i, i≤p.limit p.last →
    G (p.edge b) (p.moved b p.last i)=site X b (F p.last i)

theorem before_zero (u : j≤p.last) (z : j=p.last → p.prior l t) :
    Agree (p.dstShape j) (p.srcShape j) l := by
  intro i q
  have v := p.known u z 0 i q
  rw [p.initial,after,p.add_zero,Nat.add_zero] at v
  exact v

theorem start_size (u : j≤p.last) : p.room 0 j=p.limit j := by
  have e := p.ports u 0
  rwa [p.initial,p.stay_zero] at e

theorem spare_zero (u : j≤p.last) (l : x≤p.limit j) (s : Spare (p.dstShape j) p.depth x) :
    Spare (p.srcShape j) p.depth x := by
  have a : Spare (p.after 0 j) p.depth x := by
    apply p.spare_at u
    · rw [p.initial,p.start_size u];exact l
    rw [p.initial];exact s
  have v : p.after 0 j=p.srcShape j := funext fun i => by rw [after,p.add_zero,Nat.add_zero]
  rwa [v] at a

variable {p}
namespace Input
variable (a : Input p X F)
include a

theorem initial_clear (l : j≤p.last) (q : x≤p.room 0 j) (z : Spare (p.dstShape j) p.depth x) :
    Calm (expand X 0) F p.dstShape p.depth j (F j x) := by
  rw [p.start_size l] at q
  rcases a.base.clear (Nat.lt_succ_of_le l) q (p.spare_zero l q z) with g|g|⟨i,t,u,c,e⟩
  · exact .inl g
  · exact .inr (.inl g)
  exact .inr (.inr ⟨i,t,u,by rw [p.unchanged (u.trans_le l)];exact c,e⟩)

theorem initial_ports (v : l≤p.depth) (u : j≤p.last)
    (q : beta (p.dstShape j) l t≤p.room 0 j) (e : Par p.next l t j i) :
    Ports (expand X 0) F p.dstShape i j l t := by
  have y : j=p.last → p.prior l t := by
    intro h;subst j
    rw [←p.edge_0] at e q
    exact (p.visible_new v 0 e).mp q
  have after_old := p.before_zero u y
  have before_old : Agree (p.dstShape i) (p.srcShape i) l := by
    rw [p.unchanged (e.lt.trans_le u)]
    exact fun _ _ => rfl
  have z : Par p.old l t j i := (p.parent_zero u y).symm.trans e
  have b := p.visible_old v u z y
  obtain ⟨α,β⟩ := a.base.read v (Nat.lt_succ_of_le u) b z
  exact ⟨α.reshape before_old.symm after_old.symm,β.reshape before_old.symm after_old.symm⟩

theorem initial : Strip p X F F 0 := by
  refine ⟨?_,fun _ _ => rfl,rfl,?_⟩
  · rw [p.edge_0]
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro j l
      rw [p.start_size (Nat.le_of_lt_succ l)];exact a.base.col l
    · intro j l
      rw [p.start_size (Nat.le_of_lt_succ l)];exact a.base.lim l
    · intro i j u l
      rw [p.start_size (Nat.le_of_lt_succ (u.trans l))];exact a.base.sep u l
    · intro j x u q z
      exact a.initial_clear (Nat.le_of_lt_succ u) q z
    intro i j l t v u q z
    exact a.initial_ports v (Nat.le_of_lt_succ u) q z
  intro i _;rw [p.edge_0,p.stay_zero];rfl
end Input

namespace Strip
variable (s : Strip p X F G b)
include s
theorem finish : Full (expand X b) p.next G p.depth p.cap (p.edge b) := by
  have u (i : ℕ) (z : i<p.edge b) : p.room b i=stop p.next p.depth p.cap i := p.cut_new z
  have g := p.next_good (p.edge b+1)
  refine s.draw.crop g (List.prefix_refl _) (Nat.le_succ _) ?_ ?_
  · intro j l;rw [u j l]
  intro j l;rw [←u j l];exact s.draw.lim (Nat.lt_succ_of_lt l)
end Strip

end Deal
end YNext.Tower
