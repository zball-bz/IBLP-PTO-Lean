import YNext.TreeInitial

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

theorem Push.dense (p₀ : Push F K c a l) (p : Dense F) : Dense (extend F c a l) := by
  intro x y s t v h
  rcases info.mp h with ⟨w,e⟩|⟨r,g,rfl⟩
  · subst s
    exact held (p t v (p₀.valid w).2)
  exact longer (p t v g)

theorem Edits.dense (e : Edits K n F G) (p : Dense F) : Dense G := by
  induction e with
  | refl => exact p
  | step _ g => exact g.dense p
  | thenDo _ _ h w => exact w (h p)

theorem start_here (p : 0<K) (r : ℕ) (h : 0<n) :
    Push (begin K r n) K 0 1 0 := by
  obtain ⟨i,j,t⟩ := (begin_sound K r n).follow h ((begin_sound K r n).first h)
  have cap : bump 1 K≤(begin K r n).limit :=
    (base_increasing K).monotone (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨begin_sound _ _ _,h,⟨t.leaf,?_⟩,(Row.bump_mono_exponent _ p).trans cap⟩
  intro a b l
  obtain ⟨v,_,e⟩ := Finset.mem_image.mp (show a∈labels K r from b)
  have g : 0<v := (base_increasing K).lt_iff_lt.mp (l.trans_eq e.symm)
  exact (Row.bump_mono_exponent _ p).trans (((base_increasing K).monotone g).trans_eq e)

structure Prepared (F : Frame) (K r : ℕ) : Prop where
  enough : 0<K
  safe : Strict F K
  width : F.width=23
  limit : F.limit=base K (r+2)
  two : Two F
  dense : Dense F
  bands : ∀ ⦃i x⦄, i≤r → x<F.width → ∃ a, In F x a ∧ Table.InBand K i a

theorem startup (p : 0<K) (r : ℕ) :
    ∃ G, Nonempty (Edits K 0 (begin K r 23) G) ∧ Prepared G K r := by
  have h := start_here p r (by decide : 0<23)
  have v := original K r 23
  have t : Two (extend (begin K r 23) 0 1 0) := by
    intro x b
    have m : Branch (begin K r 23) 0 1 x := (Nat.zero_le x).eq_or_lt.imp_right
      (fun l => v l b h.room.leaf)
    rw [two_eq]
    exact Push.info.mpr (.inr ⟨_,(h.valid m).2,(Push.act m).trans (skip_at _ _)⟩)
  obtain ⟨G,⟨e⟩,u⟩ := normalize h.sound 0 (fun _ l => (Nat.not_lt_zero _ l).elim)
  let y := Edits.thenDo (.step le_rfl h) e
  refine ⟨G,⟨y⟩,p,u,y.width,y.carry.limit,e.second t,y.dense v,?_⟩
  intro i x j l
  have n := l.trans_eq y.width
  have z : In (begin K r 23) x (base K (i+1)) := base_at K (Nat.succ_lt_succ (Nat.lt_succ_of_le j))
  have a := y.carry.leaf n z
  rw [y.columns] at a
  have b := base_band p i
  exact ⟨_,a,(y.carry.high _ _ _ le_rfl).trans b.1,
    fun _ h => (y.carry.high _ _ _ h.le).trans (b.2 _ h)⟩

#print axioms startup
end
end YNext.TreeBook
