import YNext.Forest

/-! Interface chains and safety conditions on the finite pattern. The
numerical conditions are a reformulation of the classes C and D of
hzyhhzy's "IBLP 01" papers. The proofs use the actual forward-oriented
rows of IBLP030, including the extra edge at the centre. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

def dim (r : Line) := r.count-1
def headPt (r : Line) := r.dst 0
def pn (r : Line) (b : Bool) : ℕ → ℕ := if b then r.dst else r.atN
def Used (r : Line) (x : ℕ) : Prop :=
  (∃ t, 0<t ∧ t ≤ r.count ∧ r.atN t=x) ∨
  (∃ t, 0<t ∧ t ≤ dim r ∧ r.dst t=x)

def Site (X : Diagram) (i : ℕ) : Prop := 0 < i ∧ i ≤ X.length

/-- Both partial chains are made of genuine parent edges. -/
structure Straight (X : Diagram) (r : Line) (i : ℕ) : Prop where
  sh : Shape r i
  kind : Kind r
  front : Track X r.atN r.count
  back : Track X r.dst (dim r)
  filled : ∀ x ∈ r.pts, Under X x i

/-- Width bound plus the side condition at a cut of equal width. -/
def Matches (r s : Line) : Prop :=
  dim s=0 ∨ dim s=1 ∨ dim s=dim r

def OpenTop (r : Line) : Prop := dim r+2 ≤ r.period

def Visit (X : Diagram) (i j : ℕ) : Prop :=
  2 ≤ dim (line X j) ∧ (line X j).period=dim (line X j)+1 ∧
  headPt (line X j)=headPt (line X i) ∧
  ∀ t, j ≤ t → t ≤ X.length → Under X i t → Under X j t

structure Audit (X : Diagram) : Prop where
  tree : Planar X
  row : ∀ {i}, Site X i → Straight X (line X i) i
  ports : ∀ {i t}, Site X i → 0<t → t<dim (line X i) →
    dim (line X ((line X i).dst t))=t ∧ OpenTop (line X ((line X i).dst t))
  cuts : ∀ {i}, Site X i → 0<dim (line X i) →
    Matches (line X i) (line X (line X i).pivot) ∧
    (dim (line X (line X i).pivot)=dim (line X i) → OpenTop (line X (line X i).pivot))
  wall : ∀ {i j}, Site X i → 0<dim (line X i) → j ≤ X.length →
    Under X (line X i).pivot j → ¬ Used (line X j) (line X i).minPt
  earlier : ∀ {i j}, Site X i → 2 ≤ dim (line X i) → (line X i).dst 1 ≤ j → j < i →
    ¬ Used (line X j) (headPt (line X i))
  low : ∀ {i}, Site X i → dim (line X i) ≤ 1 → 0<(line X i).father →
    2 ≤ dim (line X (line X i).father) → OpenTop (line X (line X i).father)
  visit : ∀ {i j}, Site X i → 2 ≤ dim (line X i) → j ≤ X.length →
    Under X i j → Used (line X j) (headPt (line X i)) → Visit X i j

namespace Straight
variable (a : Straight X r n)
include a

theorem count : r.count=dim r+1 := by unfold dim;have := a.sh.posCount;omega
theorem tip : r.dst (dim r)=n := a.sh.dstEnd
theorem right (l : t ≤ dim r) : r.dst t ∈ r.pts := a.sh.dstMem (by rw [a.count];omega)
theorem left (l : t ≤ r.count) : r.atN t ∈ r.pts :=
  r.idxMem (l.trans_lt a.sh.within)
theorem reach (l : t ≤ dim r) : Under X (r.dst t) n := a.filled _ (a.right l)
theorem tail (l : t<dim r) : r.dst t<n := a.sh.dstOld (by rw [a.count];omega)
theorem height : Site X n := by
  have g := a.front.edge 0 a.sh.posCount
  have z := a.sh.pivotLt
  have p : 0<n := by omega
  by_cases q : dim r = 0
  · have h := a.kind.2 (by rw [a.count,q])
    have e : r.atN 1=n := by rw [←a.tip,Line.dst,q,h]
    exact ⟨p,e ▸ g.bound⟩
  have t := a.back.edge (dim r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega),a.tip] at t
  exact ⟨p,t.bound⟩

theorem root : Under X r.pivot n := a.filled _ (a.left (by rw [a.count];unfold dim;omega))
theorem pin (p : 0<dim r) : Site X r.pivot := by
  have l : r.minPt<r.pivot := a.front.strict p (by rw [a.count];omega)
  exact ⟨Nat.zero_lt_of_lt l,a.sh.pivotLt.le.trans a.height.2⟩
theorem head_lt (p : 0<dim r) : headPt r<n := a.tail p
theorem lowHead : r.pivot ≤ headPt r := by
  have h := a.sh.kind
  have g := a.kind.1
  have q : dim r ≤ r.period := by unfold dim;rcases h with e|e|e <;> first | have := g e;omega | omega
  exact a.sh.mono (show dim r ≤ r.period+0 by omega) (by have := a.sh.len;omega)

theorem frontTrack : Track X r.atN (dim r) := a.front.slice (by rw [a.count];omega)
theorem chain (b : Bool) : Track X (pn r b) (dim r) := by
  cases b
  · exact a.frontTrack
  exact a.back

theorem touch {h : Bool} (p : 0<t) (l : t ≤ dim r) : Used r (pn r h t) := by
  cases h
  · exact .inl ⟨t,p,by rw [a.count];omega,rfl⟩
  exact .inr ⟨t,p,l,rfl⟩

theorem atPos (p : 0<t) (l : t ≤ dim r) : Site X (r.dst t) := by
  have q := a.back.strict p l
  exact ⟨by omega,(a.reach l).le.trans a.height.2⟩

theorem fwd (p : 0<dim r) : r.atN (dim r-1)= (line X r.pivot).father := by
  have v := a.frontTrack.edge (dim r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at v
  exact v.father.symm

theorem backFather (p : 0<dim r) : r.dst (dim r-1)=r.father := by
  have v := a.back.edge (dim r-1) (by omega)
  rw [Nat.sub_add_cancel (by omega),a.tip] at v
  have e := a.sh.dstFather (by rw [a.count];omega)
  exact e

theorem flat (h : dim r=0) : r.minPt=r.pivot ∧ r.father=r.pivot := by
  have g : r.count=1 := by rw [a.count,h]
  have e := a.kind.2 g
  have v : r.pts.length=2 := by rw [a.sh.sum,g,e]
  rw [Line.minPt,Line.father,Line.pivot,g,v]
  exact ⟨rfl,rfl⟩

theorem center : Qedge X r.pivot r.center := by
  have g := a.front.edge (dim r) (by rw [a.count];omega)
  rw [←a.count] at g
  exact g

theorem positive (h : Used r x) : 0<x := by
  rcases h with ⟨j,l,t,rfl⟩|⟨j,l,t,rfl⟩
  · exact Nat.zero_lt_of_lt (a.front.strict l t)
  exact Nat.zero_lt_of_lt (a.back.strict l t)

theorem member (h : Used r x) : x ∈ r.pts := by
  rcases h with ⟨j,l,t,rfl⟩|⟨j,l,t,rfl⟩
  · exact a.left t
  exact a.right t

theorem ceiling (h : Used r x) : x≤n := a.sh.bounded (a.member h)

theorem head_free (h : OpenTop r) : ¬ Used r (headPt r) := by
  intro b
  rcases b with ⟨j,_,l,e⟩|⟨j,p,l,e⟩
  · exact (a.sh.strictly (show j < r.period+0 by unfold OpenTop at h;have := a.count;omega)
      (by have := a.sh.len;omega)).ne e
  exact (a.back.strict p l).ne e.symm

end Straight

theorem audit_rows (a : Audit X) : Rows X := fun _ p l => (a.row ⟨p,l⟩).sh

theorem dst_map {g : ℕ → ℕ} (h : Mapped g r s) (a : Shape r n) (l : t ≤ dim r) :
    s.dst t=g (r.dst t) := by
  rw [Line.dst,h.per,h.val (by unfold dim at l;have := a.sum;have := a.posCount;omega)]
  rfl

theorem dim_map {g : ℕ → ℕ} (h : Mapped g r s) : dim s=dim r := by rw [dim,h.count];rfl

theorem head_map {g : ℕ → ℕ} (h : Mapped g r s) (a : Shape r n) :
    headPt s=g (headPt r) := dst_map h a (Nat.zero_le _)

theorem min_map {g : ℕ → ℕ} (h : Mapped g r s) (a : Shape r n) :
    s.minPt=g r.minPt := h.val (by have := a.longer;omega)

theorem used_map {g : ℕ → ℕ} (h : Mapped g r s) (a : Shape r n) (m : Used s z) :
    ∃ y, Used r y ∧ g y=z := by
  rcases m with ⟨j,p,l,e⟩|⟨j,p,l,e⟩
  · rw [h.count] at l
    rw [h.val (l.trans_lt a.within)] at e
    exact ⟨_,.inl ⟨_,p,l,rfl⟩,e⟩
  rw [dim_map h] at l
  rw [dst_map h a l] at e
  exact ⟨_,.inr ⟨_,p,l,rfl⟩,e⟩

#print axioms Straight.center
#print axioms used_map
end YNext
