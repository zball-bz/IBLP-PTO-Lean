import YNext.Predecessor

/-! Reuse the old final column up to (but not including) the control
position. Then take the remainder of the new root column from the
high copy. The overlapping formulas agree on every marked point. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}


structure BlockStep (p : Plan) (X : Diagram) (F : ℕ→ℕ→ℕ) (R : Profile)
    (G : ℕ→ℕ→ℕ) (b : ℕ) : Prop where
  input : Input p X F
  rules : Rules p R
  prev : Window p X F R G b

def stitch (p : Plan) (R : Profile) (X : Diagram) (b : ℕ)
    (F G : ℕ→ℕ→ℕ) (j i : ℕ) :=
  if j<p.edge b ∨ (j=p.edge b ∧ i<p.point (R.height j)) then G j i
  else
    let y := j-(b+1)*p.Q.length
    insert p.seam (2*p.inc (b+1) y) (site X (b+1) ∘ F y) i


namespace BlockStep
variable (s : BlockStep p X F R G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T" => p.stretch (b+1)
local notation "S" => stitch p R X b F G
include s

theorem stage : AtBlock K := s.input.stage b

theorem prior : V <+: W := Exact.prior s.stage

omit s in
theorem kept (h : j<N) : S j=G j := by
  funext i
  exact if_pos (.inl h)

omit s in
theorem lent (h : i<p.point (R.height N)) : S N i=G N i := if_pos (.inr ⟨rfl,h⟩)

theorem fixed (h : j<p.src) : S j=F j := (kept (h.trans (p.edge_gt b))).trans (s.prev.fixed j h)
theorem first : S 0=F 0 := (kept (Nat.zero_lt_of_lt (p.edge_gt b))).trans s.prev.first

omit s in
theorem late (l : p.src≤j) (q : j=p.src → p.point (R.height N)≤ i) :
    S (E j) i=insert p.seam (2*p.inc (b+1) j) ((K).φ ∘ F j) i := by
  have neq : ¬(E j<N ∨ E j=N ∧ i<p.point (R.height (E j))) := by
    rcases l.eq_or_lt with e|e
    · subst j
      rw [p.overlap]
      exact fun h => h.elim (Nat.lt_irrefl _) (fun h => (q rfl).not_gt h.2)
    have v := p.new_lt e (b+1)
    rw [p.overlap] at v
    omega
  rw [stitch,if_neg neq,p.forward l,Nat.add_sub_cancel]

omit s in
theorem fresh (l : p.src<j) :
    S (E j)=insert p.seam (2*p.inc (b+1) j) ((K).φ ∘ F j) :=
  funext fun _ => late l.le (by omega)

theorem seam_mark (i : ℕ) :
    S N (T p.src i)=(K).φ (F p.src i) := by
  rcases lt_or_ge i (p.point p.floor) with l|l
  · have a : T p.src i<p.point (R.height N) := by
      rw [s.rules.cut,←p.keep]
      exact lift_strict l
    rw [lent a,←p.incoming,s.prev.last _ (by rw [p.stop_last];exact Nat.le_sub_one_of_lt (p.through_lt l))]
    exact (s.input.pay _ l b).symm
  have a : p.point (R.height N)≤T p.src i := by
    rw [s.rules.cut,←p.keep]
    exact lift_le l
  rw [←p.overlap b]
  exact (late (p:=p) (R:=R) (F:=F) (G:=G) (X:=X) (b:=b) le_rfl (fun _ => a)).trans
    (insert_base p.seam_pos _ _ _)

theorem mark (q : i≤p.stop j) :
    S (E j) (T j i)=(K).φ (F j i) := by
  rcases lt_trichotomy j p.src with v|rfl|v
  · rw [p.stable v,s.fixed v,p.no_inc (p.inc_early v _)]
    exact (s.input.keep v q _).symm
  · rw [p.overlap];exact s.seam_mark i
  rw [fresh v,stretch,insert_base p.seam_pos]
  rfl

omit s in
theorem seam_prev (i : ℕ) (l : p.point p.floor-1≤ i) :
    T p.src i=i+2*p.inc (b+1) p.src := by
  cases e : p.upper with
  | false => simp [stretch,p.inc_off e]
  | true =>
    rw [point,if_pos e] at l
    exact lift_high (by unfold H at l;unfold seam;omega)

theorem seam_track :
    Track W (S N) (T p.src (p.stop p.src)) := by
  constructor
  intro i l
  rcases lt_or_ge (i+1) (p.point (R.height N)) with a|a
  · rw [lent (by omega : i<p.point (R.height N)),lent a]
    have h := s.prev.sheet.col (Nat.lt_succ_self N)
    exact (h.edge i (by rw [atStep,p.span_last];omega)).lift s.prior
  rw [s.rules.cut] at a
  have q := p.root_size
  have w := p.point_pos p.floor
  rw [seam_prev (p:=p) (b:=b) _ (by omega)] at l
  let u := i+1-2*p.inc (b+1) p.src
  have m : p.point p.floor≤u := by unfold u;omega
  have n : u≤p.stop p.src := by unfold u;omega
  have h : T p.src (u-1)=i := by rw [seam_prev (p:=p) (b:=b) _ (by omega)];unfold u;omega
  have g : T p.src u=i+1 := by rw [seam_prev (p:=p) (b:=b) _ (by omega)];unfold u;omega
  have c := s.seam_mark (u-1)
  have d := s.seam_mark u
  rw [h] at c
  rw [g] at d
  rw [c,d]
  exact s.input.first_edge b m n

theorem seam_stretch :
    Stretch K (F p.src) (S (E p.src)) p.seam (2*p.inc (b+1) p.src) (p.stop p.src) := by
  rw [p.overlap]
  exact ⟨p.seam_pos,s.seam_track,fun i _ => s.seam_mark i⟩

#print axioms seam_stretch
end BlockStep
end Plan
end YNext.Band
