import YNext.Table
import YNext.NativeRules

/-! The actual bad-root address determines a payment and all the
infinite target mountains. No extra parent or model assumptions. -/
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


structure Coincide (M N : Mountains) (n : ℕ) : Prop where
  levels : ∀ l j, j<n → (M l).height j=(N l).height j
  parent : ∀ l t j, j<n → ((M l).row t).parent j=((N l).row t).parent j

namespace Coincide
variable (a : Coincide M N n) {h : ℕ}
include a

theorem at_col (l : j<n) : shape M d h j=shape N d h j := by
  funext i
  rw [shape,shape,a.levels i _ l]

theorem symm : Coincide N M n :=
  ⟨fun l j h => (a.levels l j h).symm,fun l t j h => (a.parent l t j h).symm⟩

theorem law (v : Good M d h n) : Good N d h n := by
  refine ⟨fun j l => (a.levels d j l).ge.trans (v.bound _ l),?_⟩
  intro l t i j u z e m b
  have q : Par M l t j i := (a.parent l t j z).trans e
  obtain ⟨y,g⟩ := v.lower u z q m b
  rw [←a.levels _ _ (q.lt.trans z),←a.levels _ _ z]
  exact ⟨(ParentForest.root_prefix_congr _ _ n (a.parent m _) j z).symm.trans y,g⟩

theorem draw (w : Full X M F d h n) : Full X N F d h n := by
  have endEq : ∀ j, j<n → stop N d h j=stop M d h j := by
    intro j l
    rw [stop,stop,a.at_col l]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro j l;rw [endEq _ l];exact w.col l
  · intro j l;rw [endEq _ l];exact w.lim l
  · intro i j l u;rw [endEq _ (l.trans u)];exact w.sep l u
  · intro j i l v q
    rw [endEq _ l] at v
    rw [←a.at_col l] at q
    rcases w.clear l v q with f|f|⟨x,t,c,k,e⟩
    · exact .inl f
    · exact .inr (.inl f)
    refine .inr (.inr ⟨x,t,c,?_,e⟩)
    rwa [←a.at_col (c.trans l)]
  intro i j l t r u z e
  rw [endEq _ u,←a.at_col u] at z
  unfold Ports
  rw [←a.at_col u,←a.at_col (e.lt.trans u)]
  exact w.read r u z (show Par M l t j i from (a.parent l t _ u).trans e)

end Coincide

structure Deal where
  word : ZeroY.Expr
  depth : ℕ
  cap : ℕ
  layer : ℕ
  slot : ℕ
  src : ℕ
  paid : Numeric.findBadRoot word.values word.legal (word.values.length-1)=some ⟨layer,slot,src⟩
  legal : layer≤depth
  bound : ∀ j, j<word.values.length → (native word depth).height j≤ cap

namespace Deal
variable (p : Deal)

abbrev last := p.word.values.length-1
theorem bad : Numeric.BadAt (OneY.PairPTO.Native.word p.word) p.layer p.slot p.last p.src :=
  (Numeric.findBadRoot_sound _ _ _ p.paid).2
abbrev Q := (Numeric.badAtTerminalContext (OneY.PairPTO.Native.word p.word) p.bad).coordinates
abbrev new (b : ℕ) := p.Q.parentCopy b
abbrev edge (b : ℕ) := p.Q.width b
abbrev old := native p.word
abbrev next := Numeric.expandedMountain (OneY.PairPTO.Native.word p.word) p.bad
abbrev srcShape := shape p.old p.depth p.cap
abbrev dstShape := shape p.next p.depth p.cap

theorem sl : p.src<p.last := p.Q.root_lt_last
theorem seed : Par p.old p.layer p.slot p.last p.src := p.bad.1
theorem len : p.word.values.length=p.last+1 := by
  have h := p.sl
  unfold last at *;omega
theorem edge_len (b : ℕ) : (Numeric.expand p.word b).values.length=p.edge b := by
  change (Numeric.expandValues _ _ b).length=_
  rw [Numeric.expandValues_of_badRoot _ _ _ p.paid,Numeric.reconstructedValues_length];rfl
theorem initial (j : ℕ) : p.new 0 j=j := p.Q.parentCopy_zero _
theorem early (l : j<p.src) (b : ℕ) : p.new b j=j := p.Q.parentCopy_good _ l
theorem forward (l : p.src≤j) (b : ℕ) : p.new b j=j+b*p.Q.length := p.Q.parentCopy_bad _ l
theorem edge_0 : p.edge 0=p.last := by rw [edge,CopyCoordinates.Context.width,Nat.zero_mul,Nat.add_zero];rfl
theorem overlap (b : ℕ) : p.new (b+1) p.src=p.edge b := by
  rw [p.forward le_rfl,Nat.succ_mul,edge,CopyCoordinates.Context.width]
  have h : p.src+p.Q.length=p.Q.x := p.Q.root_add_length
  omega
theorem last_at (b : ℕ) : p.new b p.last=p.edge b := p.forward p.sl.le _
theorem progress (b : ℕ) : p.edge b<p.edge (b+1) := by
  unfold edge CopyCoordinates.Context.width;rw [Nat.succ_mul]
  have := p.Q.length_pos;omega
theorem edge_gt (b : ℕ) : p.src<p.edge b := p.sl.trans_le (Nat.le_add_right _ _)
theorem new_lt (l : i<j) (b : ℕ) : p.new b i < p.new b j := by
  unfold new CopyCoordinates.Context.parentCopy
  split_ifs <;> omega
theorem cover (a : p.edge b≤y) (l : y≤p.edge (b+1)) :
    ∃ j, p.src≤j ∧ j≤p.last ∧ y=p.new (b+1) j := by
  rw [←p.overlap,p.forward le_rfl] at a
  rw [←p.last_at,p.forward p.sl.le] at l
  refine ⟨y-(b+1)*p.Q.length,by omega,by omega,?_⟩
  rw [p.forward (by omega),Nat.sub_add_cancel (by omega)]

theorem good : Good p.old p.depth p.cap (p.last+1) :=
  Good.raw (s:=p.word) (by rw [←p.len];exact p.bound)

theorem coincide (b : ℕ) : Coincide p.next (native (Numeric.expand p.word b)) (p.edge b) := by
  constructor
  · intro l j a
    rw [←p.edge_len] at a
    exact (Numeric.expandValues_height_of_badRoot _ _ b p.paid l a).symm
  intro l t j a
  rw [←p.edge_len] at a
  exact (Numeric.expandValues_parent_of_badRoot _ _ b p.paid l t a).symm

theorem upper_cap (j : ℕ) : (p.next p.depth).height j≤p.cap := by
  have w : ∀ i, i<p.Q.x → (p.old p.depth).height i≤p.cap :=
    fun i l => p.good.bound _ (Nat.lt_succ_of_lt l)
  rcases p.legal.eq_or_lt with e|e
  · rw [next,←e,Numeric.expandedMountain_active]
    rw [←e] at w
    exact Chart.cap (Numeric.badAtTerminalContext _ p.bad) w _
  rw [next,Numeric.expandedMountain_above _ _ e]
  let C := OrdinaryCopy.Context.mk (p.old p.depth) p.Q
  exact w _ (C.source0_bounds j)

theorem next_good (n : ℕ) : Good p.next p.depth p.cap n := by
  have l : n≤p.edge n := by
    have a := Nat.mul_le_mul_left n p.Q.length_pos
    rw [Nat.mul_one] at a
    unfold edge CopyCoordinates.Context.width;omega
  have e := p.coincide n
  apply Good.short _ l
  apply e.symm.law
  apply Good.raw
  intro j q
  rw [←e.levels _ _ q]
  exact p.upper_cap j

end Deal
end YNext.Tower
