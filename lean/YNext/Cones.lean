import YNext.Deal

/-! A distinct cone on each lower layer. Its highest incoming parent
edge is precisely the slot where new positions may be inserted. -/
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


abbrev floor (i : ℕ) := (p.old i).height p.src
abbrev top (i : ℕ) := (p.old i).height p.last
def cut (i : ℕ) := p.floor i+1
def cone (j i : ℕ) := i<p.layer ∧ (p.old i).rootAt (p.floor i) j=p.src
instance (j i : ℕ) : Decidable (p.cone j i) := by unfold cone;infer_instance

def add (b j : ℕ) : Sizes :=
  fun i => if p.cone j i then b*(p.top i-p.floor i) else 0
def after (b j : ℕ) : Sizes := fun i => p.srcShape j i+p.add b j i
def moved (b j : ℕ) := weave (p.srcShape j) p.cut (p.add b j) (p.depth+1)

theorem origin (a : i<p.layer) : p.cone p.src i := ⟨a,(p.old i).top_root p.src⟩
theorem paid_at (a : i<p.layer) :
    (p.old i).rootAt (p.floor i) p.last=p.src ∧ p.floor i<p.top i :=
  p.good.lower p.legal (Nat.lt_succ_self _) p.seed i a
theorem hit (a : i<p.layer) : p.cone p.last i := ⟨a,(p.paid_at a).1⟩

theorem cone_le (h : p.cone j i) : p.src≤j := h.2 ▸ (p.old i).rootAt_le (p.floor i) j

theorem cone_lt (h : p.cone j i) (l : p.src<j) : p.floor i<(p.old i).height j := by
  rcases ((p.old i).rootAt_eq_iff_path (r:=p.floor i) rfl).mp h.2 with g|g
  · exact (ancestor_bounds _ g).2
  exact (l.ne g).elim

theorem cone_height (h : p.cone j i) : p.floor i≤(p.old i).height j := by
  rcases (p.cone_le h).eq_or_lt with e|e
  · rw [←e]
  exact (p.cone_lt h e).le

@[simp] theorem add_zero (j i : ℕ) : p.add 0 j i=0 := by simp [add]
theorem frozen (l : p.layer≤ i) (b j : ℕ) : p.add b j i=0 :=
  if_neg (fun h => l.not_gt h.1)
theorem add_early (l : j<p.src) (b i : ℕ) : p.add b j i=0 :=
  if_neg (fun h => l.not_ge (p.cone_le h))
theorem add_pos (h : 0<p.add b j i) : p.cone j i :=
  of_not_not (fun l => by rw [add,if_neg l] at h;omega)
theorem gap_end (b j : ℕ) : p.add b j p.depth=0 := p.frozen p.legal _ _
theorem bump (a : 0<p.add b j i) : p.cut i≤p.srcShape j i := by
  have c := p.add_pos a
  rw [srcShape,shape_low (c.1.trans_le p.legal)]
  exact Nat.succ_le_succ (p.cone_height c)
theorem bump_lt (a : 0<p.add b j i) (u : p.src<j) : p.cut i<p.srcShape j i := by
  have c := p.add_pos a
  rw [srcShape,shape_low (c.1.trans_le p.legal)]
  exact Nat.succ_lt_succ (p.cone_lt c u)

theorem stable (b j : ℕ) :
    Stable (p.srcShape j) (p.after b j) p.cut (p.add b j) p.depth :=
  ⟨⟨fun _ _ => rfl,fun _ _ a => p.bump a⟩,fun _ _ => Nat.succ_pos _,p.gap_end b j⟩

theorem stay_zero (j i : ℕ) : p.moved 0 j i=i := by
  unfold moved
  have z (n : ℕ) : weave (p.srcShape j) p.cut (p.add 0 j) n i=i := by
    induction n with
    | zero => rfl
    | succ n ih => rw [weave_next,ih,p.add_zero];simp
  exact z _

theorem stay_early (l : j<p.src) (b i : ℕ) : p.moved b j i=i := by
  have h : p.add b j=p.add 0 j := by funext v;rw [p.add_early l,p.add_zero]
  rw [moved,h];exact p.stay_zero _ _

theorem rise (a : i<p.layer) (b : ℕ) :
    p.floor i + p.add (b+1) p.src i = p.top i + p.add b p.last i := by
  rw [add,if_pos (p.origin a),add,if_pos (p.hit a),Nat.succ_mul]
  have := (p.paid_at a).2
  omega

theorem copy_level (e : Par p.old l t j i) (a : p.floor l≤t) (b : ℕ) :
    p.add b i l=p.add b j l := by
  have g := (p.old l).nested_roots (c:=j) (p:=i) a e
  simp only [add,cone,g]

theorem tandem (q : j≤p.last) (u : l≤p.depth) (e : Par p.old l t j i)
    (v : m<l) (b : ℕ) :
    Together (p.srcShape i m) (p.srcShape j m) (p.cut m) (p.add b i m) (p.add b j m) := by
  obtain ⟨eq,lt⟩ := p.good.lower u (Nat.lt_succ_of_le q) e m v
  have same (le : p.floor m≤(p.old m).height i) : p.add b i m=p.add b j m := by
    have w := (p.old m).rootAt_rootAt le j
    rw [eq] at w
    simp only [add,cone,w]
  simp only [srcShape,shape_low (v.trans_le u)]
  refine ⟨Nat.succ_lt_succ lt,?_,?_⟩
  · intro r
    have h := p.cone_height (p.add_pos r)
    exact ⟨Nat.succ_le_succ h,(same h).symm⟩
  intro g a
  have h := p.cone_height (p.add_pos g)
  have w : (p.old m).height i<p.floor m :=
    lt_of_not_ge (fun z => g.ne' ((same z).symm.trans a))
  exact ⟨Nat.succ_lt_succ w,Nat.succ_le_succ h⟩

theorem paired (q : j≤p.last) (u : l≤p.depth) (e : Par p.old l t j i) (b : ℕ) :
    Pair (p.srcShape i) (p.after b i) (p.srcShape j) (p.after b j)
      p.cut (p.add b i) (p.add b j) (p.depth+1) l :=
  ⟨Nat.lt_succ_of_le u,(p.stable _ _).toWiden,(p.stable _ _).toWiden,
    fun _ v => p.tandem q u e v b⟩

end Deal
end YNext.Tower
