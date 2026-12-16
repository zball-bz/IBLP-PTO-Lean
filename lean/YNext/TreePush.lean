import YNext.TreeSkip

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

open Row (bump)

structure Push (F : Frame) (K c : ℕ) (a : Row) (l : ℕ) : Prop where
  base : Sound F K
  source : c<F.width
  room : Tail F c a (l+1)
  cap : bump a (l+1)≤F.limit

def Branch (F : Frame) (c : ℕ) (a : Row) (x : ℕ) := c=x ∨ F.arrow a c x

def move (F : Frame) (c : ℕ) (a : Row) (l x : ℕ) (s : Row) :=
  if Branch F c a x then skip a l s else s

def extend (F : Frame) (c : ℕ) (a : Row) (l : ℕ) : Frame where
  width := F.width
  limit := F.limit
  leaves x := if Branch F c a x then insert a ((F.leaves x).image (skip a l)) else F.leaves x
  arrow t x y := (∃ s, F.arrow s x y ∧ move F c a l x s=t) ∨ t=a ∧ F.arrow a x y

namespace Push
variable (p₀ : Push F K c a l)
local notation "G" => extend F c a l
local notation "M" => move F c a l
local notation "B" => Branch F c a

omit p₀ in
theorem act (h : B x) : M x s=skip a l s := if_pos h

omit p₀ in
theorem keep (h : ¬B x) : M x s=s := if_neg h

omit p₀ in
theorem mono (F : Frame) (c : ℕ) (a : Row) (l x : ℕ) : StrictMono (move F c a l x) := by
  by_cases h : Branch F c a x
  · exact fun _ _ e => by rw [act h,act h];exact skip_strict a l e
  exact fun _ _ e => by rw [keep h,keep h];exact e

omit p₀ in
theorem info : In G x s ↔ (B x ∧ s=a) ∨ ∃ t, In F x t ∧ M x t=s := by
  by_cases h : B x
  · simp [In,extend,move,h]
  simp [In,extend,move,h]

omit p₀ in
theorem mapped (e : In F x s) : In G x (M x s) := info.mpr (.inr ⟨_,e,rfl⟩)

omit p₀ in
theorem arrow : (G).arrow t x y ↔ (∃ s, F.arrow s x y ∧ M x s=t) ∨ t=a ∧ F.arrow a x y := Iff.rfl

omit p₀ in
theorem longer (e : F.arrow s x y) : (G).arrow (M x s) x y := arrow.mpr (.inl ⟨_,e,rfl⟩)

omit p₀ in
theorem held (e : F.arrow a x y) : (G).arrow a x y := arrow.mpr (.inr ⟨rfl,e⟩)

omit p₀ in
theorem head (e : (G).arrow a x y) : F.arrow a x y := by
  rcases arrow.mp e with ⟨s,u,h⟩|⟨_,v⟩
  · by_cases b : B x
    · rw [act b] at h;exact (skip_ne _ _ _ h).elim
    rw [keep b] at h;exact h ▸ u
  exact v

omit p₀ in
theorem prior (e : (G).arrow s x y) : ∃ t, F.arrow t x y ∧
    t≤s ∧ s≤M x t ∧ (s=a ∨ s=M x t) := by
  have h (t) : t≤M x t := by unfold move;split;exact skip_incr _ _ _;exact le_rfl
  rcases arrow.mp e with ⟨t,r,rfl⟩|⟨rfl,r⟩
  · exact ⟨_,r,h _,le_rfl,.inr rfl⟩
  exact ⟨_,r,le_rfl,h _,.inl rfl⟩

include p₀

theorem height : l<K := by
  obtain ⟨j,b,t⟩ := p₀.base.follow p₀.source p₀.room.leaf
  exact (t.maximal p₀.room p₀.cap).trans b

theorem valid (h : B x) : x<F.width ∧ In F x a :=
  h.elim (by rintro rfl;exact ⟨p₀.source,p₀.room.leaf⟩)
    (fun e => ⟨(p₀.base.shape e).2.1,(p₀.base.shape e).2.2.2⟩)

theorem sends (b : B x) (e : F.arrow s x y) (h : a≤s) : B y := by
  have u := p₀.base.lower e (p₀.valid b).2 h
  exact .inr (b.elim (by rintro rfl;exact u) (fun q => p₀.base.chain q u))

theorem outside (b : B y) (n : ¬B x) (e : F.arrow s x y) (h : a<s) :
    bump a (l+1)≤s := by
  have r : x< c := by
    rcases b with rfl|b
    · exact (p₀.base.shape e).1
    by_contra! t
    rcases t.eq_or_lt with rfl|t
    · exact n (.inl rfl)
    exact n (.inr (p₀.base.common b e t (.prior h.le)).1)
  rcases b with rfl|b
  · exact p₀.room.stop (p₀.base.shape e).2.2.2 h
  by_contra! low
  have f : Blocked (F.leaves c) a s := fun _ g w => low.trans_le (p₀.room.stop g w)
  exact h.not_ge (p₀.base.toOrdered.clash e b r f).2.2

end Push
#print axioms Push.outside
end
end YNext.TreeBook
