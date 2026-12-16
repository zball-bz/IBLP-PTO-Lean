import YNext.Vertical

/-! An arbitrary finite pattern of insertions on a parent chain.
The inverse address is computed by bounded search. -/
namespace YNext.Tower
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open YNext.Band (A B H B_pos B_step B_le B_strict Vertical Face liftAt more skip
  lift_low lift_high lift_le lift_strict lift_step lift_nil more_nil skip_before skip_top
  skip_end Together point_of)
abbrev Sizes := ℕ → ℕ
variable {X Y : Diagram} {k : Block} {r : Line}
variable {f g F G M N S T C D₀ D₁ : Sizes}
variable {i j l m n q t u v x y z b : ℕ}


structure Warp where
  atSlot : ℕ → ℕ
  zero : atSlot 0=0
  strict : StrictMono atSlot

instance : CoeFun Warp (fun _ => ℕ→ℕ) := ⟨Warp.atSlot⟩

namespace Warp
variable (w : Warp)

def inc (i : ℕ) := w (i+1)-w i-1
def restore (f : Sizes) (i : ℕ) :=
  let x := Nat.findGreatest (fun j => w j≤ i) i
  f x+(i-w x)

theorem step (i : ℕ) : w (i+1)=w i+w.inc i+1 := by
  have h : w i<w (i+1) := w.strict (Nat.lt_succ_self i)
  unfold inc;omega

theorem mon (l : i≤j) : w i≤w j := w.strict.monotone l
theorem lt (l : i<j) : w i<w j := w.strict l
theorem grows (i : ℕ) : i≤w i := w.strict.id_le i

theorem read (l : j≤w.inc i) : w.restore f (w i+j)=f i+j := by
  have u : Nat.findGreatest (fun x => w x≤w i+j) (w i+j)=i := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨(w.grows i).trans (Nat.le_add_right _ _),fun _ => Nat.le_add_right _ _,?_⟩
    intro x e _
    have t := w.mon (show i+1≤x from e)
    rw [w.step] at t;omega
  rw [restore,u,Nat.add_sub_cancel_left]

theorem original (f : Sizes) (i : ℕ) : w.restore f (w i)=f i := w.read (Nat.zero_le _)

theorem locate (lt : t<w l) : ∃ i j, i<l ∧ j≤w.inc i ∧ t=w i+j := by
  induction l with
  | zero => rw [w.zero] at lt;omega
  | succ l ih =>
    rw [w.step] at lt
    rcases lt_or_ge t (w l) with h|h
    · obtain ⟨i,j,u,a,e⟩ := ih h
      exact ⟨i,j,by omega,a,e⟩
    exact ⟨l,t-w l,by omega,by omega,by omega⟩

theorem locate_last (lt : t<w l+n) :
    (∃ i j, i<l ∧ j≤w.inc i ∧ t=w i+j) ∨ (∃ j, j<n ∧ t=w l+j) := by
  rcases lt_or_ge t (w l) with d|d
  · exact .inl (w.locate d)
  exact .inr ⟨t-w l,by omega,by omega⟩

end Warp

variable {w : Warp}

structure Stretch (k : Block) (w : Warp) (f F : Sizes) (n : ℕ) : Prop where
  data : Track (out k) F (w n)
  mark : ∀ i, i≤n → F (w i)=k.φ (f i)

def Aligned (k : Block) (w : Warp) (g G : Sizes) (n : ℕ) :=
  ∀ i, i≤n → ∀ j, j≤w.inc i → G (w i+j)=k.φ (g i)+j

namespace Stretch
variable (s : Stretch k w f F n)
include s

theorem slice (h : i≤n) : Stretch k w f F i :=
  ⟨s.data.slice (w.mon h),fun _ l => s.mark _ (l.trans h)⟩

theorem inner_len (l : i<n) :
    (inner (out k) (k.φ (f i)) (k.φ (f (i+1)))).length=w.inc i := by
  rw [←s.mark _ l.le,←s.mark _ l]
  exact (point_of s.data (w.lt (Nat.lt_succ_self i)) (w.mon l)).1

theorem inner_val (l : i<n) (q : j≤w.inc i+1) :
    pathAt (k.φ (f i)) (inner (out k) (k.φ (f i)) (k.φ (f (i+1)))) (k.φ (f (i+1))) j =
    F (w i+j) := by
  rw [←s.mark _ l.le,←s.mark _ l]
  exact (point_of s.data (w.lt (Nat.lt_succ_self i)) (w.mon l)).2 _ (by rw [w.step];omega)

end Stretch

theorem restored (h : ∀ i, i<n → Inserted (out k) (k.φ (f i)) (w.inc i) (k.φ (f (i+1)))) :
    Stretch k w f (w.restore (k.φ ∘ f)) n := by
  refine ⟨⟨?_⟩,fun _ _ => w.original _ _⟩
  intro t l
  obtain ⟨i,j,q,e,rfl⟩ := w.locate l
  rw [w.read e]
  rcases e.eq_or_lt with rfl|lt
  · rw [←w.step,w.original]
    exact (h i q).last
  rw [Nat.add_assoc,w.read lt]
  exact (h i q).track.edge _ lt

theorem stretch_high (h : AtBlock k) (track : Track k.X f n)
    (lim : ∀ i, i<n → k.P≤f (i+1) ∧ f (i+1)<k.X.length)
    (rate : ∀ i, i<n → width k (f (i+1))=w.inc i) :
    Stretch k w f (w.restore (k.φ ∘ f)) n := by
  apply restored
  intro i l
  rw [←rate i l]
  exact Exact.inserted_edge h (lim i l).1 (lim i l).2 (track.edge i l)

theorem aligned_restore : Aligned k w g (w.restore (k.φ ∘ g)) n :=
  fun _ _ _ l => w.read l

end YNext.Tower
