import YNext.Strip
import YNext.FastSite

attribute [local csimp] YNext.Fast.site_eq

/-! Construct the physical grid after one additional copy. Its joint
column is made from the old incomplete column and the copied root. -/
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

structure Pass (p : Deal) (X : Diagram) (F G : Grid) (b : ℕ) : Prop where
  input : Input p X F
  prev : Strip p X F G b

def grid (p : Deal) (X : Diagram) (b : ℕ) (F G : Grid) (j i : ℕ) :=
  if j<p.edge b ∨ (j=p.edge b ∧ i<p.point (p.dstShape j)) then G j i
  else
    let y := j-(b+1)*p.Q.length
    (p.moved (b+1) y).restore (site X (b+1) ∘ F y) i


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

theorem stage : AtBlock K := s.input.stage b
theorem prior : V <+: W := Exact.prior s.stage

omit s in
theorem kept (h : j<N₀) : Z j=G j := funext fun _ => if_pos (.inl h)
omit s in
theorem lent (h : i<P₁) : Z N₀ i=G N₀ i := if_pos (.inr ⟨rfl,h⟩)
theorem fixed (h : j<p.src) : Z j=F j := (kept (h.trans (p.edge_gt b))).trans (s.prev.fixed j h)
theorem first : Z 0=F 0 := (kept (Nat.zero_lt_of_lt (p.edge_gt b))).trans s.prev.first

omit s in
theorem late (l : p.src≤j) (q : j=p.src → P₁≤ i) :
    Z (E j) i=(T₁ j).restore ((K).φ ∘ F j) i := by
  have neq : ¬(E j<N₀ ∨ E j=N₀ ∧ i<p.point (p.dstShape (E j))) := by
    rcases l.eq_or_lt with e|e
    · subst j
      rw [p.overlap]
      exact fun h => h.elim (Nat.lt_irrefl _) (fun h => (q rfl).not_gt h.2)
    have v := p.new_lt e (b+1)
    rw [p.overlap] at v
    omega
  rw [grid,if_neg neq,p.forward l,Nat.add_sub_cancel]

omit s in
theorem fresh (l : p.src<j) :
    Z (E j)=(T₁ j).restore ((K).φ ∘ F j) :=
  funext fun _ => late l.le (by omega)

theorem seam_mark (i : ℕ) : Z N₀ (T₁ p.src i)=(K).φ (F p.src i) := by
  rcases lt_or_ge i P₀ with l|l
  · have a : T₁ p.src i<P₁ := by rw [←p.root_point];exact (T₁ _).lt l
    rw [lent a,←p.incoming,s.prev.last _ (p.prior_point l)]
    exact (s.input.pay _ l b).symm
  have a : P₁≤T₁ p.src i := by rw [←p.root_point];exact (T₁ _).mon l
  rw [←p.overlap b]
  exact (late (p:=p) (F:=F) (G:=G) (X:=X) (b:=b) le_rfl (fun _ => a)).trans
    ((T₁ _).original _ _)

theorem mark (q : i≤p.limit j) : Z (E j) (T₁ j i)=(K).φ (F j i) := by
  rcases lt_trichotomy j p.src with v|rfl|v
  · rw [p.early v,s.fixed v,p.stay_early v]
    exact (s.input.keep v q _).symm
  · rw [p.overlap];exact s.seam_mark i
  rw [fresh v,(T₁ _).original];rfl

theorem seam_track : Track W (Z N₀) (T₁ p.src (p.limit p.src)) := by
  constructor
  intro i l
  obtain ⟨t,j,a,q,rfl⟩ := (T₁ _).locate l
  rcases lt_or_ge (t+1) P₀ with low|high
  · have w : T₁ p.src t+j+1<P₁ := by
      have e := (T₁ p.src).lt low
      rw [p.root_point,(T₁ _).step t] at e
      omega
    rw [lent (Nat.lt_of_succ_lt w),lent w]
    have h := s.prev.draw.col (Nat.lt_succ_self N₀)
    exact (h.edge _ (by rw [p.last_new];omega)).lift s.prior
  have m : tip (p.srcShape p.src) p.layer≤t := by
    unfold point alpha pt A B at high
    rw [tip_eq];omega
  have z := p.flat m (b+1)
  rw [z] at q
  simp only [show j=0 by omega,Nat.add_zero]
  have f := (T₁ p.src).step t
  simp only [z,Nat.add_zero] at f
  rw [←f,s.seam_mark,s.seam_mark]
  exact s.input.first_edge b high a

theorem seam : Stretch K (T₁ p.src) (F p.src) (Z (E p.src)) (p.limit p.src) := by
  rw [p.overlap]
  exact ⟨s.seam_track,fun i _ => s.seam_mark i⟩

end Pass
end Deal
end YNext.Tower
