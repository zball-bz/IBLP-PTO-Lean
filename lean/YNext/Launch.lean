import YNext.ReadAll
import IBLPShift.FiniteRoof

/-! The exact 02 staircase at every finite depth. Its left track
exposes a usable triple for each moving band. -/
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

def triggers (X : Diagram) (f : Sizes) (d : ℕ) :=
  ∀ j, j<d → line X (f (2*j+4))=three (f (2*j+2)) (f (2*j+3)) (f (2*j+4))

def span (d : ℕ) := 2*d+2
structure Launch (X : Diagram) (f g : Sizes) (d : ℕ) : Prop where
  main : ThreeRun X (f (span d)) (g 1)
  front : Track X f (span d)
  right : Track X g (span d-1)
  joint : f (span d)=g 0
  endAt : g (span d-1)+1=X.length
  rows : ∀ i, 0< i → i<span d → Vertical X f g i
  blue : triggers X f d

structure Wide (X : Diagram) (f g : Sizes) (d n : ℕ) : Prop where
  valid : Path IBLP.D X
  front : Track X f n
  right : Track X g n
  sep : f n<g 0
  term : g n=X.length
  rows : ∀ i, 0< i → i≤n → Vertical X f g i
  blue : triggers X f d

namespace Origin

def left (n : ℕ) : Sizes
  | 0 => 0
  | j+1 => pathAt 1 (Bands.T n) (Bands.a n) j
def right (n i : ℕ) := Bands.a n+i

theorem bound (n : ℕ) : span (n+1)=(Bands.T n).length+2 := by
  rw [span,Bands.T_len];omega

theorem stop_left (n : ℕ) : left n (span (n+1))=Bands.a n := by
  rw [bound,left,pathEnd]
theorem stop_right (n : ℕ) : right n (span (n+1)-1)=Bands.tip n := by
  rw [right,bound,Bands.tip,Bands.b];omega

theorem front (n : ℕ) : Track (Bands.X n) (left n) (span (n+1)) := by
  refine ⟨?_⟩
  intro j l
  cases j with
  | zero =>
    exact (Qedge.lift (X:=four) (a:=0) (b:=1) ⟨by decide,by decide,rfl⟩ (Bands.anchor n))
  | succ j =>
    rw [bound] at l
    exact (Bands.road n).each (i:=j) (by omega)

theorem preserve (l : i≤span (n+1)) : left (n+1) i=left n i := by
  rcases l.eq_or_lt with rfl|a
  · rw [stop_left,bound,left,Bands.T,pathRight 1 _ _ 0,pathZero]
  cases i with
  | zero => rfl
  | succ i =>
    rw [bound] at a
    rw [left,left,Bands.T,pathLeft (by omega)]

theorem next (n : ℕ) : left (n+1) (span (n+1)+1)=Bands.b n := by
  rw [bound,left,Bands.T,pathRight 1 _ _ 1];rfl

theorem marks (n : ℕ) : triggers (Bands.X n) (left n) (n+1) := by
  induction n with
  | zero =>
    intro i l;rw [show i=0 by omega];rfl
  | succ n ih =>
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|a
    · rw [show 2*(n+1)+4=span (n+2) by unfold span;omega,stop_left,
        show 2*(n+1)+2=span (n+1) by unfold span;omega,preserve le_rfl,stop_left,
        show 2*(n+1)+3=span (n+1)+1 by unfold span;omega,next]
      change line (Bands.X (n+1)) (Bands.X (n+1)).length=_
      rw [activeLine,(Bands.blue n).row];rfl
    have q : 2*i+4≤span (n+1) := by unfold span;omega
    have z := (front n).pos (by omega) q
    have e := (front n).le q le_rfl
    rw [stop_left] at e
    rw [preserve q,preserve (by omega : 2*i+2≤span (n+1)),
      preserve (by omega : 2*i+3≤span (n+1)),lineInitial (Bands.earlier n) e z]
    exact ih _ a

theorem record (l : i≤(Bands.T n).length) :
    line (Bands.X (n+1)) (right n (i+1))=
    IBLP.native (Bands.b n) (quad 0 1 (Bands.a n) (Bands.b n)) (Bands.T n) i := by
  have r : right n (i+1)=Bands.b n+i := by rw [right,Bands.b];omega
  rw [r,Bands.step,lineInitial (List.prefix_append _ _)
    (by rw [Bands.tip_len,Bands.tip];omega) (by unfold Bands.b;omega)]
  exact Bands.body _ _ l

theorem side (n : ℕ) : Track (Bands.X (n+1)) (right n) (span (n+1)-1) := by
  refine ⟨?_⟩
  intro i l
  rw [bound] at l
  cases i with
  | zero => exact Bands.entry n
  | succ i =>
    have t := show i+1≤(Bands.T n).length by omega
    have h := (Bands.family_data n).parent t
    have e : right n (i+1)=Bands.b n+i := by rw [right,Bands.b];omega
    refine ⟨by unfold right;omega,?_,by rw [record t,e,h]⟩
    rw [←Bands.terminal,Bands.tip,Bands.b,right];omega

theorem vertical (l : i≤(Bands.T n).length) :
    Vertical (Bands.X (n+1)) (left n) (right n) (i+1) := by
  have h := Bands.family_data n
  unfold Vertical
  rw [record l]
  refine ⟨?_,h.minAt l,h.pivotAt l,h.centerAt l,?_⟩
  · rw [(h.parts l).1];have := h.size;omega
  intro j b
  rw [h.cells l]
  cases j with
  | zero => exact .inl ⟨0,by change 1<2;decide,rfl,rfl,rfl⟩
  | succ j =>
    exact .inr ⟨j,by omega,rfl,rfl,by unfold right Bands.b;omega⟩

theorem launch (n : ℕ) : Launch (op IBLP.B (n+2)) (left n) (right n) (n+1) := by
  rw [expand_op (X:=IBLP.B) (by decide)]
  change Launch (Bands.X (n+1)) _ _ _
  refine ⟨by rw [stop_left];exact Bands.blue n,(front n).extend (Bands.earlier n),
    side n,stop_left n,by rw [stop_right,Bands.terminal],?_,?_⟩
  · intro i a l;rw [bound] at l
    obtain ⟨j,rfl⟩ : ∃j, i=j+1 := ⟨i-1,by omega⟩
    exact vertical (by omega)
  intro i l
  have q : 2*i+4≤span (n+1) := by unfold span;omega
  have e := (front n).le q le_rfl
  rw [stop_left] at e
  rw [lineInitial (Bands.earlier n) e ((front n).pos (by omega) q)]
  exact marks n _ l
#print axioms launch
end Origin
end YNext.Tower
