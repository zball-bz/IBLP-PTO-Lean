import Carry.Crossing

/-! In the uniform integer coordinates one can project a table onto a
subsequence. A moving root is sent by the subsequence map, a public
one is unchanged. The maps also have a value at the open right end. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Price (old liftPrice)
variable {r n m b c u k i j x y z p l q t : ℕ} {D E F : Scores} {f g : ℕ → ℕ}

structure Map (r n m : ℕ) (D E : Scores) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  stop : f n ≤ m
  src : Good r n D
  tgt : Good r m E
  read : ∀ ⦃i x y p⦄, i<r → x≤y → y<n → p<D i x y → f p<E i (f x) (f y)
  top : ∀ ⦃x y⦄, x≤y → y<n → D r x y≤E r (f x) (f y)

theorem Map.inside (a : Map r n m D E f) (l : x<n) : f x<m :=
  (a.mono l).trans_le a.stop

theorem Map.identity (a : Good r n D) : Map r n n D D id :=
  ⟨strictMono_id,le_rfl,a,a,fun _ _ _ _ _ _ _ e => e,fun _ _ _ _ => le_rfl⟩

theorem Map.trans (a : Map r n m D E f) (b : Map r m l E F g) :
    Map r n l D F (g ∘ f) :=
  ⟨b.mono.comp a.mono,(b.mono.monotone a.stop).trans b.stop,a.src,b.tgt,
    fun _ _ _ _ h v y p => b.read h (a.mono.monotone v) (a.inside y) (a.read h v y p),
    fun _ _ v y => (a.top v y).trans (b.top (a.mono.monotone v) (a.inside y))⟩

theorem Map.trim (a : Map r n m D E f) (h : b≤n) (v : l≤m) (w : f b≤l) :
    Map r b l D E f :=
  ⟨a.mono,w,a.src.trim h,a.tgt.trim v,
    fun _ _ _ _ i x y p => a.read i x (y.trans_le h) p,
    fun _ _ x y => a.top x (y.trans_le h)⟩

theorem room (h : StrictMono f) (a : ℕ) : ∃ p, a≤f p := ⟨a,h.id_le a⟩

def floorAt (h : StrictMono f) (v : ℕ) := Nat.find (room h v)

theorem floor_spec (h : StrictMono f) : p<floorAt h t ↔ f p<t := by
  constructor
  · intro a
    by_contra! e
    exact a.not_ge (Nat.find_min' (room h t) e)
  intro a
  by_contra! l
  exact a.not_ge ((Nat.find_spec (room h t)).trans (h.monotone l))

theorem floor_full (h : StrictMono f) (t : ℕ) :
    floorAt h (f t+1)=t+1 := by
  have v := (floor_spec (p:=t) (t:=f t+1) h).mpr (Nat.lt_succ_self _)
  have w : f t+1≤f (t+1) := h (Nat.lt_succ_self _)
  exact le_antisymm (Nat.find_min' (room h (f t+1)) w) v

def pull (r : ℕ) (E : Scores) (h : StrictMono f) : Scores :=
  fun i x y => if i<r then floorAt h (E i (f x) (f y))
               else min (x+1) (E i (f x) (f y))

theorem low (h : StrictMono f) (hi : i<r) :
    p<pull r E h i x y ↔ f p<E i (f x) (f y) := by
  rw [pull,if_pos hi,floor_spec]

theorem last (h : StrictMono f) (D : Scores) (r x y : ℕ) :
    pull r D h r x y=min (x+1) (D r (f x) (f y)) := by simp [pull]

theorem isGood (h : StrictMono f) (v : f n≤m) (a : Good r m E) :
    Good r n (pull r E h) := by
  have small : Priority.Small r n (pull r E h) := by
    intro i x y hi xy yb
    rw [pull]
    split
    · exact Nat.find_min' (room h _) ((a.1 hi (h.monotone xy) ((h yb).trans_le v)).trans
        (show f x+1≤f (x+1) from h (Nat.lt_succ_self _)))
    exact min_le_left _ _
  refine ⟨small,?_,?_⟩
  · intro i hi
    have g := a.2.1 hi
    refine ⟨?_,fun l b => small hi.le l.le b,?_⟩
    · intro x xb
      rw [pull,if_pos hi,g.diag ((h xb).trans_le v),floor_full]
    intro x y z xy yz zb
    have e := g.same (h xy) (h yz) ((h zb).trans_le v)
    apply Native.score_ext
    intro p
    simp only [Nat.lt_min,low h hi]
    simpa only [Nat.lt_min] using (show f p < min (E i (f x) (f y)) (E i (f y) (f z)) ↔
      f p < min (E i (f x) (f z)) (E i (f y) (f z)) from by rw [e])
  intro i j x y ij jr xy yn pos
  have l : 0<E j (f x) (f y) := by
    rw [pull] at pos
    split at pos
    · rw [floor_spec] at pos;omega
    omega
  rw [pull,if_pos (ij.trans_le jr),a.2.2 ij jr (h xy) ((h yn).trans_le v) l,floor_full]

theorem projection (h : StrictMono f) (v : f n≤m) (a : Good r m E) :
    Map r n m (pull r E h) E f :=
  ⟨h,v,isGood h v a,a,fun _ _ _ _ hi _ _ p => (low h hi).mp p,by
    intro x y _ _;rw [last];exact min_le_right ..⟩

#print axioms projection
end OneY.PairPTO.Window.Relax.Pocket
