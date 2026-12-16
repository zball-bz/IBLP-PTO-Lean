import YNext.Advance

/-! The last staircase of four[m+2] supplies a working row.
The entirely formal extra level k controls simultaneous duplication
of the diagonal. Lower levels of the copied columns then form
a full initial segment of the one-layer 1-Y mountain. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Price)
open OneY.PairPTO.Price (old old_of_lt old_of_ge old_cut old_strict)
namespace Chart
variable {Q V : ℕ → ℕ → Option ℕ} {f g : ℕ → ℕ → ℕ} {H : ℕ}

open Stair

def seedGrid (k j t : ℕ) := if j=0 then spine t else col k t

theorem grid (k : ℕ) : Grid 2 (k+1) (seedGrid k) := by
  constructor
  · intro j t u _ h v
    rw [seedGrid,seedGrid]
    split
    · exact rising h
    exact (track (n:=k) le_rfl).strict h v
  intro i j t l b v
  have d : i=0 := by omega
  have e : j=1 := by omega
  rw [d,e]
  exact rising (show t<k+2 by omega)

def opening (k b : ℕ) (t j : ℕ) : Option ℕ :=
  if j=0 ∨ (k≤t ∧ j≤b) then none else some (j-1)

theorem make_more (k b : ℕ) : Move (b+1) b k (opening k b) (opening k (b+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro j h t
    rw [opening,opening]
    split_ifs <;> first | rfl | omega
  · intro t h
    rw [opening,opening,if_neg (by omega),if_neg (by omega)]
  intro j a u t d
  rcases (show j=b ∨ j=b+1 by omega) with rfl|rfl
  · rw [opening,opening,if_pos (by omega),if_pos (by omega)];rfl
  rw [opening,opening,if_neg (by omega),if_neg (by omega),Option.map_some,Nat.add_sub_cancel,
    old_cut (Nat.lt_succ_self _)]
  simp

theorem active_row (k : ℕ) :
    (active (layer k)).pivot=spine (k+1) ∧ dim (active (layer k))=k+1 := by
  rw [←activeLine,edge]
  have h := dim_at (k:=k) le_rfl le_rfl
  have e := (cut_low (live (k:=k) le_rfl le_rfl)).1
  rw [h] at e
  exact ⟨e,h⟩

theorem pos (k : ℕ) : 0 < (active (layer k)).pivot := by
  rw [(active_row k).1]
  exact rising (Nat.zero_lt_succ _)

theorem seeded (k : ℕ) : Work (layer k) 1 0 k (k+1) (seedGrid k) (opening k 0) := by
  refine ⟨(audit k).start (WF030.sound030.ofPath (path k)) (pos k),
    grid k,Nat.lt_succ_self _,(edge k).symm,by simp [opening],?_⟩
  intro i j t b l _ e
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simp [opening] at e
  simp [opening] at e
  subst i
  have q := Nat.le_of_lt_succ l
  have z := profile (n:=k) le_rfl q
  exact ⟨by decide,dim_at (n:=k) le_rfl q,
    fun i h => z.front _ (by omega),fun _ h => z.back _ h⟩

theorem copies_work (k b : ℕ) :
    ∃ f, Work (copies (layer k) b) (b+1) b k (k+1) f (opening k b) := by
  induction b with
  | zero => exact ⟨_,seeded k⟩
  | succ b ih =>
    obtain ⟨f,h⟩ := ih
    have m := h.advance (make_more k b)
    rw [show b+1-b=1 by omega] at m
    exact ⟨_,m⟩

def parents (s : ZeroY.Expr) : ℕ → ℕ → Option ℕ :=
  fun t x => ((OneY.PairPTO.Native.level (OneY.PairPTO.Native.word s) 0).row t).parent x

theorem display_start (k n : ℕ)
    (P : ℕ → ℕ → Option ℕ)
    (eq : ∀ {t j i}, j<n+1 → t<k → P t j=some i → j=i+1) :
    ∃ f, Display (IBLP.WF030.fs (layer k) n) (n+1) k f P := by
  obtain ⟨f,w⟩ := copies_work k n
  rw [(seeded k).cut.exact_fs (path k)]
  have d := w.drop
  refine ⟨f,⟨⟨fun j t h => d.grid.climb j t (Nat.le_succ_of_le h),
    fun j t h => d.grid.sep j t (Nat.le_succ_of_le h)⟩,
    fun l => (d.grid.le l (Nat.le_succ k) le_rfl).trans (d.valid l),?_⟩⟩
  intro i j t l u v
  obtain rfl := eq l u v
  exact d.edge l (Nat.lt_succ_of_lt u) (by simp [opening,Nat.not_le_of_gt u])

#print axioms seeded
#print axioms copies_work
#print axioms display_start
end Chart
end YNext
