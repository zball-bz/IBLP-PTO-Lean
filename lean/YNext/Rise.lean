import YNext.Launch
import YNext.FastSite

attribute [local csimp] YNext.Fast.site_eq

/-! An arbitrary last staircase may be made as long as needed by
the triple at the end of the finite 02 seed. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {d : ℕ}
namespace Launch
variable (a : Launch X f g d)
local notation "K" => Block.mk X m
local notation "W" => expand X (m+1)
local notation "L" => span d

def left (X : Diagram) (f g : Sizes) (d i : ℕ) :=
  if i≤span d then f i else site X (i-span d-1) (g 1)
def rightAt (X : Diagram) (g : Sizes) (d m : ℕ) :=
  Band.insert (span d) (m+1) (site X (m+1) ∘ g)

local notation "U" => left X f g d
local notation "V" => rightAt X g d m
theorem count (d : ℕ) : 2≤span d := by unfold span;omega
theorem prior (b : i≤L) : U i=f i := if_pos b
theorem on_left (b : i<L) : V i=site X (m+1) (g i) := if_pos b

include a
theorem stage (b : ℕ) : AtBlock (Block.mk X b) := a.main.atBlock _
theorem low : (active X).minPt=f L := by rw [a.main.row];rfl
theorem live (b : i<L) :
    site X (m+1) (f i)=f i := (a.stage _).old _ (by
      change _<(active X).minPt;rw [a.low];exact a.front.strict b le_rfl)
theorem range (h : 0< i) (b : i<L) :
    (active X).pivot≤g i ∧ g i<X.length := by
  rw [a.main.pivot]
  exact ⟨a.right.le h (by omega), (a.right.le (by omega) le_rfl).trans_lt a.endAt.le⟩

theorem axis (m : ℕ) :
    Track (expand X (m+1)) U (L+m+1) := by
  refine ⟨?_⟩
  intro i h
  have t := a.stage m
  have w := count d
  have b := a.endAt
  rcases lt_trichotomy i L with l|l|l
  · rw [prior l.le,prior l]
    have q := (a.front.le (show i+1≤L from l) le_rfl)
    rw [a.joint] at q
    have e := a.right.le (Nat.zero_le (L-1)) le_rfl
    exact ((a.front.edge i l).initial (List.dropLast_prefix _)
      (by rw [List.length_dropLast];omega)).lift t.retained
  · subst i
    have e := a.right.le (show 1≤L-1 by omega) le_rfl
    rw [prior le_rfl,left,if_neg (by omega),show L+1-L-1=0 by omega]
    exact (a.main.edge.initial (List.dropLast_prefix _)
      (by rw [List.length_dropLast];omega)).lift t.retained
  rw [left,left,if_neg (by omega),if_neg (by omega),
    show i+1-L-1=(i-L-1)+1 by omega]
  exact a.main.run (by omega)

theorem source (m : ℕ) :
    Band.Stretch (Block.mk X m) f U L (m+1) L := by
  refine ⟨by have:=count d;omega,?_,?_⟩
  · rw [lift_high le_rfl,←Nat.add_assoc]
    exact a.axis _
  intro i l
  rcases l.eq_or_lt with e|e
  · subst i
    rw [lift_high le_rfl,left,if_neg (by omega),show L+(m+1)-L-1=m by omega]
    exact (a.main.before m).symm
  rw [lift_low e,prior e.le]
  exact (a.live e).symm

omit a in
theorem target (_u : i<L) :
    Band.Aligned K g V L (m+1) i := Band.aligned_insert (by have:=count d;omega)

theorem move (l : 0< i) (u : i<L) (j : ℕ) (q : j≤more L (m+1) i) :
    Vertical W U V (i+j) := by
  have g := a.range l u
  have v := Band.Vertical.grow (a.rows i l u) (a.stage m) g.1 g.2
    ((a.source m).slice u) (target u) q
  rwa [lift_low u] at v

theorem mark (l : 0< i) (u : i≤L+m) : Vertical W U V i := by
  rcases lt_or_ge i L with h|h
  · exact a.move l h 0 (Nat.zero_le _)
  have w := count d
  have g := a.move (i:=L-1) (m:=m) (by omega) (by omega) (i-(L-1))
    (by rw [more,if_pos (by omega)];omega)
  rwa [Nat.add_sub_of_le (by omega)] at g

theorem pad (m : ℕ) : ((Block.mk X m).pad (g (L-1))).length=m+1 := by
  have u := count d
  have w := a.rows (L-1) (by omega) (by omega)
  have e := a.range (i:=L-1) (by omega) (by omega)
  have v := a.stage m
  have c := v.complex e.1 e.2 w.large
  have q := Band.Face.pad_length (v:=g (L-1)) w v c
    ((a.source m).slice (show L-1+1≤L by omega))
  rwa [more,if_pos (by omega)] at q

theorem rate (p : 0< i) (u : i<L) : width K (g i)=0 := by
  have h := a.stage m
  have w := a.rows _ p u
  obtain ⟨l,r⟩ := a.range p u
  apply Exact.rate h l r
  right;left
  change (line X _).pivot<(active X).minPt
  rw [w.pivot,a.low]
  exact a.front.strict u le_rfl


omit a in
theorem last_mark (l : j≤m+1) : V (L-1+j)=site X (m+1) (g (L-1))+j := by
  have h := count d
  have e := target (m:=m) (g:=g) (X:=X) (show L-1<L by omega)
    (L-1) le_rfl j (by rw [more,if_pos (by omega)];exact l)
  rw [lift_low (by omega : L-1<L)] at e
  exact e

theorem side (m : ℕ) : Track (expand X (m+1)) (rightAt X g d m) (L+m) := by
  have h := a.stage m
  have w := count d
  constructor
  intro i l
  rcases lt_or_ge i (L-1) with lt|ge
  · have g := a.range (Nat.succ_pos _) (show i+1<L by omega)
    have e := (Exact.same_iff h g.1 g.2).mp (a.rate (Nat.succ_pos i) (by omega))
    change Qedge _ (site X (m+1) (line X _).father) _ at e
    rw [(a.right.edge _ lt).father] at e
    rw [on_left (by omega),on_left (by omega)]
    exact e
  let j := i-(L-1)
  have q : j+1≤m+1 := by unfold j;omega
  have z := a.range (i:=L-1) (by omega) (by omega)
  have p := h.complex z.1 z.2 (a.rows (L-1) (by omega) (by omega)).large
  have c : j+1≤((Block.mk X m).pad (g (L-1))).length := by rw [a.pad];exact q
  have limit := h.below p.lo p.hi
  rw [show i=L-1+j by unfold j;omega,Nat.add_assoc (L-1) j 1,
    last_mark (by omega : j≤m+1),last_mark q]
  refine ⟨by omega,?_,h.inside_parent p c⟩
  exact (Nat.add_le_add_left c _).trans limit

theorem stop : V (L+m)=(W).length := by
  have h := a.stage m
  have w := count d
  have z := a.range (i:=L-1) (by omega) (by omega)
  have u := h.frontLength (Nat.le_succ_of_le z.1)
  have t := h.step z.1
  rw [←u,a.pad] at t
  have e : X.length-1=g (L-1) := by rw [←a.endAt,Nat.add_sub_cancel]
  change _=(out K).length
  rw [out,←h.finish,show (K).X.length-1=g (L-1) from e,Block.done]
  rw [show L+m=L-1+(m+1) by omega,last_mark le_rfl]
  exact (Nat.succ.inj t).symm

theorem sep : U (L+m)<V 0 := by
  have w := count d
  have e := (a.source m).mark L le_rfl
  rw [lift_high le_rfl,a.joint] at e
  rw [on_left (by omega)]
  have u : U (L+m+1)=site X (m+1) (g 0) := by rw [Nat.add_assoc];exact e
  rw [←u]
  exact (a.axis _).strict (Nat.lt_succ_self _) le_rfl

theorem wide (m : ℕ) :
    Wide (op X (m+2)) U (rightAt X g d m) d (L+m) := by
  rw [expand_op a.main.positive]
  refine ⟨(a.stage m).out_std,(a.axis _).slice (Nat.le_succ _),a.side _,a.sep,a.stop,
    fun _ l u => a.mark l u,?_⟩
  intro i l
  have b : 2*i+4≤L := by unfold span;omega
  rw [prior b,prior (by omega : 2*i+2≤L),prior (by omega : 2*i+3≤L)]
  have z := a.front.pos (by omega) b
  have t := a.front.le b le_rfl
  rw [a.joint] at t
  have g := a.endAt
  have q := a.right.le (Nat.zero_le _) le_rfl
  exact ((a.stage m).out_low z (by change _<X.length;omega)).trans (a.blue i l)

#print axioms wide

end Launch
end YNext.Tower
