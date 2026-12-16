import YNext.Cones

/-! The native numerical update on arbitrary layers. Each lower
layer uses the already verified two-layer calculation, paired directly
with the active one. -/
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


def prior (l t : ℕ) := l<p.layer ∨ (l=p.layer ∧ t<p.slot)
def back (b j l t : ℕ) := if t<p.floor l then t else max (p.floor l) (t-p.add b j l)

theorem back_eq (h : p.add b j l=0) (t : ℕ) : p.back b j l t=t := by
  rw [back,h];split <;> omega

theorem back_bounds (b j l t : ℕ) : p.back b j l t ≤ t ∧
    (p.back b j l t<p.floor l → p.back b j l t=t) ∧
    (p.back b j l t=p.floor l → p.floor l≤t ∧ t≤p.floor l+p.add b j l) ∧
    (p.floor l<p.back b j l t → t=p.back b j l t+p.add b j l) := by
  rw [back];split <;> omega

def slice (a : l<p.layer) : Band.Plan where
  L := p.old l
  U := p.old p.layer
  Q := p.Q
  upper := true
  slot := p.slot
  cap := p.slot+1
  lowPay := by intro e;contradiction
  topPay _ := p.seed
  room _ := Nat.lt_succ_self _
  nested := fun {i j t} h =>
    (Numeric.active_parent_lower_root (OneY.PairPTO.Native.word p.word)
      (K:=p.layer) (d:=t) (x:=j) (y:=i) h a).symm

theorem slice_inc (a : l<p.layer) (b j : ℕ) :
    (p.slice a).inc b j=p.add b j l := by
  simp only [Band.Plan.inc,Band.Plan.cone,slice,Band.Plan.floor,Band.Plan.top,
    Band.Plan.src,Band.Plan.last,add,cone,a,true_and]
  rfl

theorem slice_back (a : l<p.layer) (b j t : ℕ) :
    (p.slice a).back b j t=p.back b j l t := by
  rw [Band.Plan.back,p.slice_inc];rfl

theorem height (l : j≤p.last) (v : j=p.last → i<p.layer) (b : ℕ) :
    (p.next i).height (p.new b j)=(p.old i).height j+p.add b j i := by
  rcases lt_trichotomy i p.layer with a|rfl|a
  · have w := (p.slice a).upper_rules rfl
      (Numeric.badAtTerminalContext _ p.bad).last_height
    have e := w.height (j:=j) l (fun _ => rfl) b
    rw [p.slice_inc] at e
    unfold next
    rw [Numeric.expandedMountain,dif_pos a]
    exact e
  · have h := l.lt_of_ne (by intro e;exact (Nat.lt_irrefl _ (v e)))
    rw [next,Numeric.expandedMountain_active,p.frozen le_rfl,Nat.add_zero]
    exact (Numeric.badAtTerminalContext _ p.bad).height_parentCopy h _
  have h := l.lt_of_ne (by intro e;exact a.asymm (v e))
  rw [next,Numeric.expandedMountain_above _ _ a,p.frozen a.le,Nat.add_zero]
  exact (OrdinaryCopy.Context.mk (p.old i) p.Q).height_parentCopy h _

theorem size (l : j≤p.last) (v : j=p.last → i<p.layer) (b : ℕ) :
    p.dstShape (p.new b j) i=p.after b j i := by
  unfold after dstShape srcShape
  rcases lt_or_ge i p.depth with a|a
  · rw [shape_low a,shape_low a,p.height l v]
    omega
  simp only [shape,if_neg a.not_gt,p.frozen (p.legal.trans a),Nat.add_zero]

theorem original (l : j<p.last) (i : ℕ) : (p.next i).height j=(p.old i).height j := by
  have q := p.height (i:=i) l.le (by omega) 0
  rwa [p.initial,p.add_zero,Nat.add_zero] at q

theorem unchanged (l : j<p.last) : p.dstShape j=p.srcShape j := by
  funext i;unfold dstShape srcShape;rw [shape,shape,p.original l]

theorem actual (l : j<p.last) (b : ℕ) : p.dstShape (p.new b j)=p.after b j :=
  funext fun i => p.size l.le (by omega) b

theorem partial_actual (l : j≤p.last) (b : ℕ) :
    Agree (p.dstShape (p.new b j)) (p.after b j) p.layer :=
  fun _ h => p.size l (fun _ => h) b

theorem parent_zero (u : j≤p.last) (v : j=p.last → p.prior l t) :
    ((p.next l).row t).parent j=((p.old l).row t).parent j := by
  rcases lt_trichotomy l p.layer with a|rfl|a
  · rw [next,Numeric.expandedMountain,dif_pos a]
    exact (Numeric.badAtLowerContext _ p.bad a).parent_original u
  · rw [next,Numeric.expandedMountain_active]
    exact Band.Plan.terminal_initial (Numeric.badAtTerminalContext _ p.bad) u
      (fun r => ((v r).resolve_left (Nat.lt_irrefl _)).2)
  have q : j<p.last := u.lt_of_ne (fun h => by have z := v h;unfold prior at z;omega)
  rw [next,Numeric.expandedMountain_above _ _ a]
  exact (OrdinaryCopy.Context.mk (p.old l) p.Q).parent_original q _

theorem parent (h : p.src≤j) (u : j≤p.last)
    (c : j=p.src → ¬p.prior l t) (v : j=p.last → p.prior l t) (b : ℕ) :
    ((p.next l).row t).parent (p.new b j) =
      (((p.old l).row (p.back b j l t)).parent j).map (p.new b) := by
  rcases lt_trichotomy l p.layer with a|rfl|a
  · have w := (p.slice a).low_advance rfl
      (h.lt_of_ne (fun e => c e.symm (.inl a))) u b t
    rw [p.slice_back] at w
    rw [next,Numeric.expandedMountain,dif_pos a]
    exact w
  · rw [p.back_eq (p.frozen le_rfl _ _),next,Numeric.expandedMountain_active]
    exact Band.Plan.terminal_advance (Numeric.badAtTerminalContext _ p.bad) h u
      (fun r => le_of_not_gt (fun g => c r (.inr ⟨rfl,g⟩)))
      (fun r => ((v r).resolve_left (Nat.lt_irrefl _)).2) _
  have q : j<p.last := u.lt_of_ne (fun e => by have z := v e;unfold prior at z;omega)
  rw [p.back_eq (p.frozen a.le _ _),next,Numeric.expandedMountain_above _ _ a]
  exact (OrdinaryCopy.Context.mk (p.old l) p.Q).parent_parentCopy q _ _

#print axioms parent
end Deal
end YNext.Tower
