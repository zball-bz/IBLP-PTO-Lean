import YNext.TreeFloor

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

/-! The reset retains exactly as many columns as before. At least
one right-hand column is thrown away. Every nonterminal row of the
retained prefix is literal. -/

def shorten (G : Frame) (n : ℕ) : Frame where
  width := n
  limit := G.limit
  leaves := G.leaves
  arrow a x y := G.arrow a x y ∧ y<n

theorem short_iff : (shorten G n).arrow a x y ↔ G.arrow a x y ∧ y<n := Iff.rfl

theorem short_strict (h : Strict G K) (l : n≤G.width) : Strict (shorten G n) K := by
  have r : (shorten G n).Ordered := by
    refine ⟨fun _ _ t => h.positive (t.trans_le l),fun _ _ t => h.bounded (t.trans_le l),?_,?_,?_,?_⟩
    · intro x y a t
      obtain ⟨p,v⟩ := short_iff.mp t
      exact ⟨(h.shape p).1,v,(h.shape p).2.2⟩
    · intro x y a b t p u
      obtain ⟨w,v⟩ := short_iff.mp t
      exact short_iff.mpr ⟨h.lower w p u,v⟩
    · intro x y z a t p
      obtain ⟨w,v⟩ := short_iff.mp p
      exact short_iff.mpr ⟨h.chain (short_iff.mp t).1 w,v⟩
    intro x y z a b t p e q
    obtain ⟨w,v⟩ := short_iff.mp p
    obtain ⟨a,b⟩ := h.common (short_iff.mp t).1 w e q
    exact ⟨short_iff.mpr ⟨a,(h.shape w).1.trans v⟩,short_iff.mpr ⟨b,v⟩⟩
  refine ⟨⟨r,fun _ t => h.first (t.trans_le l),fun _ _ _ t => h.height (t.trans_le l),?_⟩,?_⟩
  · intro x a v m
    obtain ⟨d,q,t⟩ := h.follow (v.trans_le l) m
    exact ⟨_,q,⟨⟨t.leaf,t.stop⟩,t.next⟩⟩
  exact fun _ _ _ _ e => h.grows (short_iff.mp e).1

def Released (F G : Frame) (K : ℕ) :=
  ∃ H c S, S+1=F.width ∧ Nonempty (Stroke F H K c S 2) ∧ G=shorten H F.width

theorem Released.nonempty (q : Released F G K) :
    ∃ H c S, S+1=F.width ∧ Nonempty (Stroke F H K c S 2) ∧
      G=shorten H F.width ∧ G.width<H.width := by
  obtain ⟨H,c,S,e,⟨v⟩,rfl⟩ := q
  refine ⟨H,c,S,e,⟨v⟩,rfl,?_⟩
  change F.width<H.width
  rw [v.size];have := v.cu;omega

namespace Stroke
variable (v₀ : Stroke F G K c S 2) (p₀ : Room F K S)
local notation "M" => shorten G F.width

include v₀ in
theorem before (x : ℕ) (h : x<S) : (M).leaves x=F.leaves x := v₀.left_leaf _ h

include v₀ in
theorem low {x y : Fin F.width} (h : y.val<S) (p : Path F α x y) :
    Path M α x y := by
  have u := v₀.left_path p h
  have m := short_strict v₀.target v₀.width
  obtain ⟨t,i,g,r⟩ := u.src
  exact ⟨m.full,⟨t,i,g,r⟩,u.low,fun _ h v => short_iff.mpr ⟨u.each _ h v,y.isLt⟩⟩

def restore : Readdress F M K S where
  source := v₀.align.orig.full
  target := (short_strict v₀.target v₀.width).full
  col x := x
  row _ := id
  mono l _ := l
  occurs := by intro x t l h;change t∈G.leaves x.val;rw [v₀.left_leaf _ l];exact h
  band _ _ := rfl
  stem {x a} _ h _ l := v₀.align.orig.height x.isLt h l
  last := by
    intro x a d l h
    have q (s) : s∈G.leaves x.val ↔ s∈F.leaves x.val := by rw [v₀.left_leaf _ l]
    exact ⟨(q _).mpr h.1,fun s t => h.2 _ ((q _).mp t)⟩
  path := fun h _ _ e r => ⟨e,v₀.low h r⟩

theorem free (x : Fin F.width) : v₀.restore.Unchanged (x:=x) := fun _ _ => rfl

end Stroke
#print axioms Stroke.restore
end
end YNext.TreeBook
