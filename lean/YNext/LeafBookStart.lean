import YNext.LeafBookReset
import YNext.TreeStarter

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}
variable {S T V m p q : ℕ} {g h : ℕ→Row} {U : Row} {t₀ : Fin F.width} {w₀ : Fin G.width}

namespace First
variable (v : TreeBook.Prepared F K r)
local notation "D₀" => v.start.ledger
include v

theorem anchors (x) (p : x<7) :
    0<(v.col x).val ∧ (v.col x).val+2<22 := by rw [v.place p];omega

theorem same (h : (D₀).Uses x t₀) : v.col x=t₀ := by
  rcases h with ⟨_,rfl|⟨i,j,s,z,_,_,rfl,rfl⟩⟩ <;> rfl

theorem every (h : (D₀).Tagged a) : ∃ x, x<7 ∧ a=3*x+1 := by
  obtain ⟨x,t,u,rfl⟩ := h
  exact ⟨x,u.1,(congrArg Fin.val (same v u)).symm.trans (v.place u.1)⟩

theorem reserve (h : (D₀).Uses x t₀) (p : Gear F K 22 (v.col x).val U) :
    Nonempty (Packet D₀ 22 U t₀) := by
  obtain rfl := (same v h).symm
  obtain ⟨u,z⟩ := anchors v x h.1
  obtain ⟨y,w,b⟩ := v.bands (le_refl r) (v.col x).isLt
  have l : (v.col x).val+2<F.width := by have := v.width;omega
  have t : (v.col x).val+1<(v.col x).val+2 := Nat.lt_succ_self _
  have f := p.full (Nat.lt_succ_self _) (t.trans z)
  refine ⟨_,_,y,⟨Nat.lt_succ_self _,t,b,v.dense (Nat.lt_succ_self _) (t.trans l) w,
    v.dense (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) l w,
    v.dense t l (v.safe.shape f).2.2.2⟩,z,?_⟩
  intro a e p
  obtain ⟨j,_,g⟩ := every v e
  rw [v.place h.1] at p ⊢
  omega

theorem first : Bears K r 7 (complete K) 6 F := by
  have g (x) (p : x<7) : ∃ b, Gear F K 22 (v.col x).val b :=
    v.gear (anchors v x p).1 (Nat.lt_of_add_right_lt (anchors v x p).2)
  choose! h q using g
  refine ⟨22,h,D₀,⟨v.enough,by decide,v.room,discipline_start _,q,?_⟩,?_⟩
  · intro x p
    have a := (q x (Nat.lt_succ_of_le p)).early
    have n : 22<F.width := by rw [v.width];decide
    exact v.dense a n (v.two (a.trans n))
  intro x y u
  exact reserve v u (q _ u.1)

end First

theorem begin (K r : ℕ) (p : 0<K) :
    ∃ G, Nonempty (Edits K 0 (TreeBook.begin K r 23) G) ∧ Bears K r 7 (complete K) 6 G := by
  obtain ⟨G,h,g⟩ := startup p r
  exact ⟨G,h,First.first g⟩

#print axioms First.first
#print axioms begin
end
end YNext.TreeBook.Table.Ledger
