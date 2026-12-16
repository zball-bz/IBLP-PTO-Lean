import YNext.Reserve

/-! After widening a initial bands, all original vertical rows
except their blue positions remain at the uniformly shifted addresses.
Keep the physical blue rows separately, as well as the pivots of both
spare slots. -/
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


def Open (a i : ℕ) := ∀ k, k<a → i≠2*k+2

structure Scaffold (X : Diagram) (f g : Sizes) (d a n : ℕ) : Prop where
  done : a≤d
  large : 2*d+6≤n
  frame : Track X f n
  route : Track X g (spread a n)
  sep : f n<g 0
  endAt : g (spread a n)≤X.length
  trigs : triggers X f d
  row : ∀ i, 0< i → i≤n → Open a i → Vertical X f (g ∘ spread a) i
  blue : ∀ i, i<a → Vertical X f (g ∘ spread i) (2*i+2)
  spare : ∀ i, i<a → ∀ j, 3≤j → j≤4 → (line X (g (4*i+j))).pivot=f (2*i+3)

namespace Scaffold
variable (s : Scaffold X f g d a n)
include s

theorem room (i : ℕ) (l : i≤n) : g (spread a i)≤X.length :=
  (s.route.le ((spread a).mon l) le_rfl).trans s.endAt

theorem old (l : i≤n) : f i<g 0 := (s.frame.le l le_rfl).trans_lt s.sep

theorem bound (i : ℕ) (w : i<a) : 4*i+4≤spread a n := by
  have := s.done;have := s.large
  rw [later (by omega)];omega

theorem trim (l : m≤n) (b : 2*d+6≤m) (fit : g (spread a m)≤Y.length)
    (same : ∀ i, 0< i → i≤g (spread a m) → line Y i=line X i) :
    Scaffold Y f g d a m := by
  have e := s.done
  have q := s.route.le (Nat.zero_le _) ((spread a).mon l)
  have r : f m < g (spread a m) := (s.old l).trans_le q
  have h : ∀ (i : ℕ), i≤spread a m → g i≤g (spread a m) :=
    fun _ p => s.route.le p ((spread a).mon l)
  have z : ∀ i, 0< i → i≤spread a m → line Y (g i)=line X (g i) :=
    fun i p u => same _ (s.route.pos p (u.trans ((spread a).mon l))) (h _ u)
  have t : ∀ i, i<a → 4*i+4≤spread a m := by
    intro i u;rw [later (by omega)];omega
  refine ⟨e,b,⟨?_⟩,⟨?_⟩,s.old l,fit,?_,?_,?_,?_⟩
  · intro i u
    have g := s.frame.edge i (u.trans_le l)
    have f := (s.frame.le u l).trans r.le
    exact ⟨g.lt,f.trans fit,by rw [same _ (Nat.zero_lt_of_lt g.lt) f,g.father]⟩
  · intro i u
    have g := s.route.edge i (u.trans_le ((spread a).mon l))
    exact ⟨g.lt,(h _ u).trans fit,by rw [z _ (Nat.succ_pos _) u,g.father]⟩
  · intro i u
    have k : 2*i+4≤m := by omega
    rw [same _ (s.frame.pos (by omega) (k.trans l)) ((s.frame.le k l).trans r.le)]
    exact s.trigs _ u
  · intro i p u w
    apply Band.Vertical.change (s.row _ p (u.trans l) w)
    exact z _ (p.trans_le ((spread a).grows i)) ((spread a).mon u)
  · intro i u
    apply Band.Vertical.change (s.blue _ u)
    rw [Function.comp_apply,blue_spread]
    exact z _ (by omega) (by have:=t _ u;omega)
  intro i u j p q
  rw [z _ (by omega) (by have:=t _ u;omega)]
  exact s.spare i u _ p q

end Scaffold

structure Ready (X : Diagram) (f g : Sizes) (d h a : ℕ) : Prop extends
    Scaffold X f g d a (reserve d h a) where
  valid : Path IBLP.D X
  stop : g (spread a (reserve d h a))=X.length

theorem initial (w : Wide X f g d (reserve d h 0)) : Ready X f g d h 0 := by
  refine ⟨⟨Nat.zero_le _,ghost ..,w.front,w.right,w.sep,w.term.le,w.blue,
    fun i p l _ => w.rows i p l,by intro i e;omega,by intro i e;omega⟩,w.valid,w.term⟩

theorem wide (d h : ℕ) (l : 0<d) :
    ∃ f g, Ready (op (op IBLP.B (d+1)) (d+2*h+6)) f g d h 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
  have w := (Origin.launch n).wide (n+1+2*h+4)
  rw [show span (n+1)+(n+1+2*h+4)=reserve (n+1) h 0 by unfold span reserve;omega] at w
  exact ⟨_,_,initial w⟩

#print axioms wide
end Init
end YNext.Tower
