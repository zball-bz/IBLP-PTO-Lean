import YNext.Opening

/-! Work with the exact numerical terminal-copy context at arbitrary
active row. Its extra right endpoint is a formal work column and is
removed when the list of copied letters is read. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

namespace Terminal
open OneY
variable (T : TerminalCopy.Context)
local notation "a₀" => CopyCoordinates.Context.y (TerminalCopy.Context.coordinates T)
local notation "x₀" => CopyCoordinates.Context.x (TerminalCopy.Context.coordinates T)
local notation "L" => CopyCoordinates.Context.length (TerminalCopy.Context.coordinates T)
local notation "K" => TerminalCopy.Context.level T
local notation "A" => TerminalCopy.Context.mountain T
local notation "W" => TerminalCopy.Context.coordinates T

def pos (b : ℕ) := x₀+b*L
def src (b : ℕ) := a₀+b*L
def matrix (b t j : ℕ) :=
  if j=pos T b then (((A).row t).parent x₀).map ((W).parentCopy b)
  else T.parent t j

theorem lt (b : ℕ) : src T b < pos T b :=
  Nat.add_lt_add_right (W).root_lt_last _
theorem shift (b : ℕ) : pos T b-src T b=L := Nat.add_sub_add_right _ _ _
theorem next (b : ℕ) : pos T (b+1)=pos T b+L := by rw [pos,pos,Nat.succ_mul,Nat.add_assoc]
theorem seam (b : ℕ) : src T (b+1)=pos T b := by
  rw [src,pos,Nat.succ_mul]
  have := (W).root_add_length
  omega
theorem pos0 : pos T 0=x₀ := by simp [pos]
theorem src0 : src T 0=a₀ := by simp [src]

theorem slope (b p : ℕ) :
    (W).parentCopy (b+1) p=old (src T b) (pos T b) ((W).parentCopy b p) := by
  rw [Price.old,shift]
  by_cases e : p<a₀
  · rw [(W).parentCopy_good _ e,(W).parentCopy_good _ e,src,if_pos (by omega)]
  rw [(W).parentCopy_bad _ (Nat.le_of_not_gt e),(W).parentCopy_bad _ (Nat.le_of_not_gt e),
    src,if_neg (by omega),Nat.succ_mul,Nat.add_assoc]

theorem old_parent (b t : ℕ) (p : K ≤ t) :
    T.parent t (src T b)=((A).row t).parent a₀ := by
  cases b with
  | zero => rw [src0];exact T.parent_original (W).root_lt_last t
  | succ b =>
    rw [seam]
    exact (T.parent_encode (W).root_lt_last le_rfl b t).trans (if_pos ⟨rfl,p⟩)

theorem keep_below (b t : ℕ) (l : t<K) :
    T.parent t (pos T b)=(((A).row t).parent x₀).map ((W).parentCopy b) :=
  (T.parent_encode (W).root_lt_last le_rfl b t).trans (if_neg (fun e => l.not_ge e.2))

theorem moved_entry (b : ℕ) (j : ℕ) (g : src T b < j) (u : j ≤ pos T b) (t : ℕ) :
    matrix T b t j = (((A).row t).parent (j-b*L)).map ((W).parentCopy b) := by
  rcases u.eq_or_lt with rfl|p
  · rw [matrix,if_pos rfl,pos,Nat.add_sub_cancel]
  have m : b*L≤j := by rw [src] at g;omega
  have l : a₀<j-b*L := by rw [src] at g;omega
  have h : j-b*L<x₀ := by rw [pos] at p;omega
  rw [matrix,if_neg p.ne]
  have k := T.parent_encode l h.le b t
  rw [CopyCoordinates.Context.encode,Nat.sub_add_cancel m,if_neg (fun e => h.ne e.1)] at k
  exact k

theorem changed (b : ℕ) :
    Move (pos T b) (src T b) K (matrix T b) (matrix T (b+1)) := by
  have p := (W).length_pos
  have less : pos T b<pos T (b+1) := by rw [next];omega
  refine ⟨?_,?_,?_⟩
  · intro j l t
    rw [matrix,matrix,if_neg (l.trans less).ne,if_neg l.ne]
  · intro t e
    rw [matrix,matrix,if_neg less.ne,if_pos rfl]
    exact keep_below T b t e
  intro j l q t h
  rw [shift]
  rcases l.eq_or_lt with rfl|g
  · have m := h rfl
    have y : src T b + L=src T (b+1) := by rw [src,src,Nat.succ_mul,Nat.add_assoc]
    rw [y,matrix,matrix,if_neg (lt T (b+1)).ne,if_neg (lt T b).ne,old_parent T _ _ m,old_parent T _ _ m]
    cases e : ((A).row t).parent a₀ with
    | none => rfl
    | some j =>
      have z := ((A).row t).parent_left e
      rw [Option.map_some,old_of_lt (by rw [src];omega)]
  have v : src T (b+1)<j+L := by rw [←show src T b+L=src T (b+1) by rw [src,src,Nat.succ_mul,Nat.add_assoc]];omega
  have m : j+L ≤ pos T (b+1) := by rw [next];omega
  rw [moved_entry T (b+1) _ v m t,moved_entry T b _ g q t,Nat.succ_mul,Nat.add_sub_add_right,
    Option.map_map]
  exact congrArg (fun f => Option.map f (((A).row t).parent (j-b*L))) (funext (slope T b))

theorem zero (t j : ℕ) (l : j≤x₀) : matrix T 0 t j = ((A).row t).parent j := by
  rw [matrix,pos0]
  rcases l.eq_or_lt with rfl|h
  · rw [if_pos rfl]
    cases ((A).row t).parent x₀ with
    | none => rfl
    | some p => rw [Option.map_some,(W).parentCopy_zero]
  rw [if_neg h.ne];exact T.parent_original h _

theorem process (a : Work X x₀ a₀ K H f (fun t => ((A).row t).parent)) (n : ℕ) :
    ∃ g, Work (copies X n) (pos T n) (src T n) K H g (matrix T n) := by
  induction n with
  | zero =>
    rw [pos0,src0]
    refine ⟨f,a.cut,a.grid,a.slot,a.endAt,by rw [zero T _ _ le_rfl];exact a.which,?_⟩
    intro i j t l u v e
    rw [zero T t j l] at e
    exact a.edge l u v e
  | succ n ih =>
    obtain ⟨g,m⟩ := ih
    have u := m.advance (changed T n)
    rw [shift,←next,←seam T n] at u
    exact ⟨_,u⟩

#print axioms changed
#print axioms process
end Terminal
end Chart
end YNext
