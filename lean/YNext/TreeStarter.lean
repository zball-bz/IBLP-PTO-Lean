import YNext.TreeReady

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
variable {S T : ℕ}

theorem bottom_one (p : 0<K) : Bottom K 1 := by
  intro i l
  change (Row.ofList [1]).coeff _=_
  exact Row.coeff_ofList_above _ _ (p.trans_le l)

theorem Bottom.next (h : Bottom K a) (p : 0<K) : Bottom K (bump a 0) := by
  intro i l
  rw [Row.coeff_bump_high (p.trans_le l),h _ l]

theorem bottom_two (p : 0<K) : Bottom K 2 := two_eq.symm ▸ (bottom_one p).next p

namespace Prepared
variable (h : Prepared F K n)
include h

theorem room : Room F K 22 := by
  refine ⟨h.safe,h.width.symm,h.two,?_,?_⟩
  · intro x y u p
    have t : y<F.width := by rw [h.width];omega
    exact h.dense u t (h.two (u.trans t))
  intro x u
  exact h.dense u (by rw [h.width];omega) (h.safe.first (by rw [h.width];omega))

theorem low_top (p : Bottom K a) : bump a K≤F.limit := by
  rw [h.limit,p.bound (bottom_one h.enough)]
  exact (base_increasing K).monotone (Nat.succ_le_succ (Nat.zero_le _))

theorem gear (a₀ : 0<x) (a₁ : x<22) : ∃ b, Gear F K 22 x b := by
  have h₂ := bottom_two h.enough
  have t : bump 2 0<F.limit :=
    (Row.bump_strictMono_exponent _ h.enough).trans_le (h.low_top h₂)
  have w := h.safe.grows (h.room.pairs a₀ a₁) t
  let S := (F.leaves x).filter (Bottom K)
  have v : S.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨w,h₂.next h.enough⟩⟩
  obtain ⟨b,q,r⟩ := S.exists_max_image id v
  obtain ⟨z,m⟩ := Finset.mem_filter.mp q
  have j := (Row.lt_bump 2 0).trans_le (r _ (Finset.mem_filter.mpr ⟨w,h₂.next h.enough⟩))
  refine ⟨b,a₁,m,j,⟨z,?_⟩,h.low_top m,fun _ l e => h.dense l (by rw [h.width];omega) z⟩
  intro s y l
  by_contra! low
  have v := Row.jump_le_of_lt_bump l.le low
  have b₀ : Bottom K s := fun i t => (Row.coeff_eq_of_jump_le v t).symm.trans (m i t)
  exact l.not_ge (r s (Finset.mem_filter.mpr ⟨y,b₀⟩))

def col (x : ℕ) : Fin F.width :=
  if p : x<7 then ⟨3*x+1,by rw [h.width];omega⟩ else ⟨0,by rw [h.width];omega⟩

theorem place (p : x<7) : (h.col x).val=3*x+1 := by rw [col,dif_pos p]

theorem ordered (q : x<y) (p : y<7) : h.col x<h.col y := by
  rw [Fin.lt_def,h.place p,h.place (q.trans p)];omega

def start : Table.Start F K n 7 where
  C := h.col
  pos _ _ := h.ordered
  band _ _ v _ := h.bands v.le (Fin.isLt _)
  paths := by
    intro i x y a d ir l q v t b
    exact ⟨h.safe.full,v.ready h.safe.full,(data_low h.enough t (ir.trans (Nat.lt_succ_self _)) b).trans_eq
      h.limit.symm,fun _ e _ => h.dense (h.ordered l q) (h.col y).isLt e⟩

end Prepared
#print axioms Prepared.gear
#print axioms Prepared.start
end
end YNext.TreeBook
