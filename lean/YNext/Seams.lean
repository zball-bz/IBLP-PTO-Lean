import YNext.Landing

/-! At the source of a new block all lower cones grow. The same
points are reached by first crossing the old complete lower bands and
then using the preceding block's copy map. -/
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


theorem through_cut (b j : ℕ) :
    p.moved b j=weave (p.srcShape j) p.cut (p.add b j) p.layer := by
  have g : ∀ i, p.layer≤ i →
      weave (p.srcShape j) p.cut (p.add b j) i=
      weave (p.srcShape j) p.cut (p.add b j) p.layer := by
    intro i h
    induction h with
    | refl => rfl
    | @step i h ih =>
      apply Warp.eq
      intro t;rw [weave_next,ih,p.frozen h];simp
  exact g _ (Nat.le_succ_of_le p.legal)

theorem past (b j t : ℕ) :
    p.moved b j (pt (p.srcShape j) p.layer t)=pt (p.after b j) p.layer t := by
  rw [p.through_cut]
  exact ((p.stable b j).trim (Nat.le_succ_of_le p.legal)).terminal _

theorem flat (z : tip (p.srcShape j) p.layer≤t) (b : ℕ) :
    (p.moved b j).inc t=0 := by
  let y := t-base (p.srcShape j) p.layer
  have e : t=pt (p.srcShape j) p.layer y := by rw [tip_eq] at z;unfold pt y;omega
  have u : t+1=pt (p.srcShape j) p.layer (y+1) := by rw [tip_eq] at z;unfold pt y;omega
  rw [Warp.inc,u,e,p.past,p.past,pt,pt];omega

theorem same_initial (a : i<p.layer) (b : ℕ) :
    p.after (b+1) p.src i=p.after b p.last i := p.overlap_shapes _ _ a

theorem incoming (b i : ℕ) :
    p.moved b p.last (p.pair i)=p.moved (b+1) p.src i := by
  by_cases v : i=0
  · subst i
    rw [(p.pair).zero,(p.moved _ _).zero,(p.moved _ _).zero]
  rcases lt_or_ge i (tip (p.srcShape p.src) p.layer) with l|l
  · obtain ⟨j,t,z,_,q,rfl⟩ := Tower.layer (Nat.pos_of_ne_zero v) l
    have a := z.trans_le p.legal
    have k := Nat.lt_succ_of_lt a
    have d := p.through j z
    have t' := skip_le d q
    rw [pair,p.through.local_point z (by omega),moved,moved,
      (p.stable _ _).local_point k (Nat.le_succ_of_le t'),
      (p.stable _ _).local_point k (Nat.le_succ_of_le q), (p.overlap_shapes b).pt_eq z.le]
    have s : p.srcShape p.src j=p.cut j := shape_low a
    have m : p.srcShape p.last j=p.top j+1 := shape_low a
    have e := p.rise z b
    have h := (p.paid_at z).2
    rw [s,m]
    congr 1
    unfold skip liftAt B cut
    split_ifs <;> omega
  obtain ⟨u,rfl⟩ : ∃ u, i=pt (p.srcShape p.src) p.layer u := by
    rw [tip_eq] at l
    exact ⟨i-base (p.srcShape p.src) p.layer,by rw [pt];omega⟩
  rw [pair,p.through.after,p.past,p.past,(p.overlap_shapes b).pt_eq le_rfl]

theorem prior_point (l : i<p.point (p.srcShape p.src)) :
    p.pair i≤p.limit p.last := by
  have u := p.pair.lt l
  rw [point,alpha,pair,p.through.after] at u
  rw [p.last_old]
  exact Nat.le_sub_one_of_lt u

theorem spare_flip (q : Agree S T p.layer) (a : p.slot<S p.layer)
    (b : p.slot<T p.layer) (l : x≤p.point S-1) (s : Spare S p.depth x) :
    Spare T p.depth x := by
  rcases s with rfl|⟨i,t,z,g,k,rfl,h⟩
  · exact .inl rfl
  have u : i≤p.layer := by
    by_contra! r
    have y := earlier_slot (S:=S) r (show A p.slot≤B (S p.layer)+1 by unfold A B;omega) g
    unfold point alpha at l
    omega
  right
  refine ⟨i,t,z,g,?_,q.pt_eq u t,?_⟩
  · rcases u.eq_or_lt with v|v
    · subst i;unfold point alpha pt A B at *;omega
    rw [←q _ v];exact k
  rcases u.eq_or_lt with v|v
  · subst i;unfold point alpha pt A B at *;omega
  rw [←q _ v];exact h

theorem spare_at (u : j≤p.last) (q : x≤p.room b (p.new b j))
    (s : Spare (p.dstShape (p.new b j)) p.depth x) :
    Spare (p.after b j) p.depth x := by
  rcases u.eq_or_lt with v|v
  · subst j
    have e := p.partial_actual (le_refl p.last) b
    rw [p.last_at] at e q s
    rw [p.last_new] at q
    refine p.spare_flip e (p.fits _) ?_ q s
    rw [after,p.frozen le_rfl,Nat.add_zero]
    exact p.both.2
  rwa [p.actual v] at s

theorem known (u : j≤p.last) (v : j=p.last → p.prior l t) (b : ℕ) :
    Agree (p.dstShape (p.new b j)) (p.after b j) l := by
  rcases u.eq_or_lt with e|e
  · obtain h|h := v e <;>
      exact (p.partial_actual u b).trim (by omega)
  rw [p.actual e]
  exact fun _ _ => rfl

end Deal
end YNext.Tower
