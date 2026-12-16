import YNext.TowerRules

/-! Which part of the final column is present? A port belongs to
the prior copy exactly when its layer and threshold precede the
actual payment lexicographically. -/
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


def point (S : Sizes) := alpha S p.layer p.slot
def stopAt (S : Grid) (n j : ℕ) :=
  if j=n then p.point (S j)-1 else tip (S j) (p.depth+1)
abbrev limit := p.stopAt p.srcShape p.last
abbrev room (b : ℕ) := p.stopAt p.dstShape (p.edge b)
abbrev pair := crossing (p.srcShape p.src) (p.srcShape p.last) p.layer

theorem overlap_shapes (b : ℕ) : Agree (p.after (b+1) p.src) (p.after b p.last) p.layer := by
  intro i h
  have l := h.trans_le p.legal
  unfold after srcShape
  rw [shape_low l,shape_low l]
  change p.floor i+1+_=p.top i+1+_
  have := p.rise h b
  omega

theorem both :
    p.slot<p.srcShape p.src p.layer ∧ p.slot<p.srcShape p.last p.layer :=
  ⟨p.seed.lo.trans_lt (p.good.size p.legal (Nat.lt_succ_of_lt p.sl)),
    p.seed.hi.trans (p.good.size p.legal (Nat.lt_succ_self _))⟩

theorem fits (b : ℕ) : p.slot<p.dstShape (p.edge b) p.layer := by
  rw [←p.overlap,p.actual p.sl,after,p.frozen le_rfl,Nat.add_zero]
  exact p.both.1

theorem point_pos (S : Sizes) : 0<p.point S := alpha_pos .. 
theorem point_fit (z : p.slot<S p.layer) :
    p.point S+1≤tip S (p.depth+1) := by
  have a := beta_fit p.legal z
  rw [beta_eq] at a
  exact Nat.le_of_succ_le a

theorem visible (h : t<S l) (q : p.slot<S p.layer) :
    beta S l t≤p.point S-1 ↔ p.prior l t := by
  have z := p.point_pos S
  have v : 2≤A p.slot := by unfold A B;omega
  have w : A p.slot≤B (S p.layer)+1 := by unfold A B;omega
  have m : 2≤B (t+1) := by unfold B;omega
  have b : B (t+1)≤B (S l)+1 := by unfold B;omega
  rw [show (beta S l t≤p.point S-1)=(beta S l t<p.point S) by apply propext;omega]
  unfold prior point alpha beta
  rcases lt_trichotomy l p.layer with a|a|a
  · exact iff_of_true (earlier_slot a b v) (.inl a)
  · subst l
    unfold pt A B;omega
  exact iff_of_false (earlier_slot a w m).not_gt (by omega)

theorem lead (h : t<S l) (q : p.slot<S p.layer) (v : ¬ p.prior l t) :
    p.point S≤alpha S l t := by
  have a := (p.visible h q).not.mpr v
  rw [beta_eq] at a
  by_contra! e
  have b : p.point S≤alpha S l t+1 := by omega
  have e0 : alpha S l t+1=p.point S := by omega
  rcases lt_trichotomy l p.layer with z|z|z
  · exact v (.inl z)
  · subst l
    unfold point alpha pt A B at e0;omega
  have g := earlier_slot (S:=S) z (show A p.slot≤B (S p.layer)+1 by unfold A B;omega)
    (show 2≤A t by unfold A B;omega)
  exact g.not_ge e.le

theorem cut_old (u : j<p.last) : p.limit j=tip (p.srcShape j) (p.depth+1) := if_neg u.ne
theorem cut_new (u : j<p.edge b) : p.room b j=tip (p.dstShape j) (p.depth+1) := if_neg u.ne
theorem last_old : p.limit p.last=p.point (p.srcShape p.last)-1 := if_pos rfl
theorem last_new (b : ℕ) : p.room b (p.edge b)=p.point (p.dstShape (p.edge b))-1 := if_pos rfl

theorem short (j : ℕ) : p.limit j≤tip (p.srcShape j) (p.depth+1) := by
  unfold limit stopAt;split
  next e => subst j;have := p.point_fit p.both.2;omega
  exact le_rfl

theorem guide : p.point (p.srcShape p.src)+1≤p.limit p.src := by
  rw [p.cut_old p.sl];exact p.point_fit p.both.1

theorem through : Flows (p.srcShape p.src) (p.srcShape p.last) p.layer :=
  p.good.flow p.legal (Nat.lt_succ_self _) p.seed

theorem visible_old (u : l≤p.depth) (a : j≤p.last) (e : Par p.old l t j i)
    (y : j=p.last → p.prior l t) :
    beta (p.srcShape j) l t≤p.limit j := by
  have z := e.hi.trans (p.good.size u (Nat.lt_succ_of_le a))
  rcases a.eq_or_lt with q|q
  · subst j;rw [p.last_old];exact (p.visible z p.both.2).mpr (y rfl)
  rw [p.cut_old q];exact Nat.le_of_succ_le (beta_fit u z)

theorem visible_new (u : l≤p.depth) (b : ℕ) (e : Par p.next l t (p.edge b) i) :
    beta (p.dstShape (p.edge b)) l t≤p.room b (p.edge b) ↔ p.prior l t := by
  rw [p.last_new]
  exact p.visible (e.hi.trans ((p.next_good _).size u (Nat.lt_succ_self _))) (p.fits b)

theorem front (l : j≤p.last) (b : ℕ) :
    Agree (p.dstShape (p.new b j)) (p.after b j) p.layer :=
  p.partial_actual l _

theorem slot_action (j t b : ℕ) (l : t≤B (p.srcShape j p.layer)+1) :
    p.moved b j (pt (p.srcShape j) p.layer t)=pt (p.after b j) p.layer t := by
  rw [moved,(p.stable b j).local_point (Nat.lt_succ_of_le p.legal) l,
    p.frozen le_rfl,Nat.mul_zero,lift_nil]

theorem point_mark (j b : ℕ) (a : p.slot<p.srcShape j p.layer) :
    p.moved b j (p.point (p.srcShape j))=p.point (p.after b j) :=
  p.slot_action j _ b (by unfold A B;omega)

theorem early_mark (j b : ℕ) (a : p.slot<p.srcShape j p.layer) :
    p.moved b j (p.point (p.srcShape j)-1)=p.point (p.after b j)-1 := by
  have w (S : Sizes) : p.point S-1=pt S p.layer (B p.slot) := by
    unfold point alpha pt A;omega
  rw [w,w,p.slot_action _ _ _ (by unfold B;omega)]

theorem root_point (b : ℕ) :
    p.moved (b+1) p.src (p.point (p.srcShape p.src))=p.point (p.dstShape (p.edge b)) := by
  rw [p.point_mark _ _ p.both.1,←p.overlap,p.actual p.sl]

theorem ports (l : j≤p.last) (b : ℕ) :
    p.room b (p.new b j)=p.moved b j (p.limit j) := by
  rcases l.eq_or_lt with h|h
  · subst j
    have e := (p.partial_actual (le_refl p.last) b).pt_eq (le_refl p.layer) (A p.slot)
    rw [p.last_at] at e
    rw [p.last_old,p.last_at,p.last_new,p.early_mark _ _ p.both.2]
    exact congrArg (·-1) e
  have e := p.new_lt h b
  rw [p.last_at] at e
  rw [p.cut_new e,p.cut_old h,p.actual h]
  exact ((p.stable b j).address le_rfl).symm

end Deal
end YNext.Tower
