import YNext.WidenOne

/-! The post-widening pair of distinguished tracks. The spare beta
is the guard copied into the first block and the new guard comes from
the second. All subsequent bands keep their usable cells. -/
namespace YNext.Tower
open IBLP hiding B
open IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}

variable {d h a : ℕ}
namespace Init

namespace Armed
variable (s : Armed X f g d a n)
local notation "K" => Block.mk X 1
local notation "W" => expand X 2
local notation "U" => 4*a+2
local notation "R" => 4*a+3
local notation "N" => spread a n
local notation "M" => spread (a+1) n
local notation "G₁" => widened X g a
include s


theorem early (u : i≤R) (z : 0< i) :
    (line W (G₁ i))=(line X (g i)) := by
  rw [widened,if_pos (by omega)]
  exact s.old z (by have:=s.bound;omega)

theorem prior (q : Warp) (z : 0< i) (l : q i≤R) (w : Vertical X f (g ∘ q) i) :
    Vertical W f (G₁ ∘ q) i := by
  unfold Vertical
  rw [Function.comp_apply,s.early l (z.trans_le (q.grows _))]
  exact Band.Face.congr w (fun _ _ => rfl) (fun j h =>
    if_pos (by have e := q.lt h;omega : q j<4*a+4))

theorem late (v : 2*a+2< i) (l : i≤n) :
    Vertical W f (G₁ ∘ spread (a+1)) i := by
  have w := s.row i (by omega) l (by intro k m;omega)
  have tr : f (n+1)<(active X).minPt :=
    s.limit.trans_le ((Nat.le_refl _).trans (by
      rw [s.start];exact s.route.le (Nat.zero_le _) (by have:=s.bound;omega)))
  have a0 := Exact.fixed_track s.block s.far tr
  have tg : Band.Aligned K (g ∘ spread a) (G₁ ∘ spread (a+1)) 1 0 i := by
    intro j _ t u
    rw [more_nil] at u
    rw [show t=0 by omega,Nat.add_zero,Nat.add_zero,lift_nil]
    exact s.foundation j
  have p : R≤spread a i := by rw [later (by omega)];omega
  obtain ⟨lo,hi⟩ := s.range p ((spread _).mon l)
  have k := Band.Vertical.grow (g:=g ∘ spread a) (l:=i) w s.block lo hi
    (a0.slice (Nat.succ_le_succ l)) tg (Nat.zero_le _)
  rwa [lift_nil,Nat.add_zero] at k

theorem old_open (p : 0< i) (l : i≤n) (v : Open (a+1) i) :
    Vertical W f (G₁ ∘ spread (a+1)) i := by
  rcases lt_or_ge i (2*a+2) with r|r
  · have w := s.row i p l (fun k h => v k (Nat.lt_succ_of_lt h))
    have t : spread a i<R := by have z := (spread a).lt r;rw [blue_spread] at z;omega
    have y := s.prior _ p t.le w
    exact Band.Vertical.congr y (fun _ _ => rfl) (by
      intro j z;rw [Function.comp_apply,Function.comp_apply,keep (z.trans_lt r)])
  exact s.late (r.lt_of_ne (v a (Nat.lt_succ_self _)).symm) l

theorem blue_kept (l : i<a+1) :
    Vertical W f (G₁ ∘ spread i) (2*i+2) := by
  apply s.prior _ (by omega) (by rw [blue_spread];omega)
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|t
  · exact s.row _ (by omega) (by have:=s.live;have:=s.large;omega) (by intro k e;omega)
  exact s.blue i t

theorem guard_before : (line X (g R)).pivot=f (2*a+3) := by
  have h := s.row (2*a+3) (by omega) (by have:=s.live;have:=s.large;omega) (by intro k h;omega)
  have e := h.pivot
  rwa [Function.comp_apply,next_spread] at e

theorem middle : (line W (G₁ (4*a+4))).pivot=f (2*a+3) := by
  rw [widened,if_neg (by omega),show 4*a+4-2=U by omega,s.run.before 1]
  let k := Block.mk X 0
  have h : AtBlock k := s.run.atBlock 0
  have q : k.P=g R := s.pivot
  have e : g R<X.length := s.range (i:=R) le_rfl (by have:=s.bound;omega) |>.2
  change (line W (k.φ (g R))).pivot=_
  have sub : out k <+: W := Exact.prior s.block
  rw [lineInitial sub (h.in_φ q.le e) (h.pos_φ q.le),Exact.forward_pivot h q.le e]
  have z : (k.row (g R)).pivot=f (2*a+3) := s.guard_before
  rw [z,h.old _ (s.kept (by have:=s.live;have:=s.large;omega))]

theorem spare_new (l : i<a+1) (v : 3≤j) (u : j≤4) :
    (line W (G₁ (4*i+j))).pivot=f (2*i+3) := by
  rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|t
  · rcases (show j=3 ∨ j=4 by omega) with rfl|rfl
    · rw [s.early (by omega) (by omega)];exact s.guard_before
    exact s.middle
  rw [s.early (by omega) (by omega)]
  exact s.spare i t j v u

theorem shifted : Scaffold W f G₁ d (a+1) n := by
  refine ⟨s.live,s.large,s.front,s.chain,?_,s.fits,?_,fun _ => s.old_open,
    fun _ => s.blue_kept,fun _ h _ => s.spare_new h⟩
  · rw [widened,if_pos (by omega)];exact s.sep
  intro i q
  have k : 2*i+4≤n := by have:=s.large;omega
  have t := s.frame.pos (by omega) k
  have u : f (2*i+4)<X.length :=
    (s.toScaffold.old k).trans_le ((s.route.le (Nat.zero_le _) le_rfl).trans s.tail.le)
  exact (s.block.out_low t u).trans (s.trigs _ q)

end Armed

theorem Ready.succ (s : Ready X f g d h a) (u : a<d) :
    ∃ Y v, Path X Y ∧ Ready Y f v d h (a+1) := by
  obtain ⟨Z,z,w⟩ := s.arm u
  let q := w.shifted
  let n := reserve d h (a+1)
  let v := Armed.widened Z g a
  let y := v (spread (a+1) n)
  let Y := (expand Z 2).take y
  have sub : Y <+: expand Z 2 := List.take_prefix _ _
  have e : Y.length=y := by unfold Y;rw [List.length_take,min_eq_left q.endAt]
  have p : Path X Y := z.trans (w.block.reaches.trans (Path.ofPrefix sub))
  exact ⟨_,_,p,q.trim le_rfl q.large e.ge
    (fun i l b => (lineInitial sub (b.trans e.ge) l).symm),s.valid.trans p,e.symm⟩

theorem ready_at (d h : ℕ) (v : 0<d) {a : ℕ} (z : a≤d) :
    ∃ X f g, Path (op (op IBLP.B (d+1)) (d+2*h+6)) X ∧ Ready X f g d h a := by
  induction a with
  | zero =>
    obtain ⟨f,g,w⟩ := wide d h v
    exact ⟨_,_,_,.here _,w⟩
  | succ a ih =>
    obtain ⟨X,f,g,p,s⟩ := ih (by omega)
    obtain ⟨Y,w,q,h⟩ := s.succ z
    exact ⟨Y,f,w,p.trans q,h⟩

#print axioms ready_at

end Init
end YNext.Tower
