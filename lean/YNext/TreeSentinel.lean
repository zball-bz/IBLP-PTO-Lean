import YNext.LeafBookStart
import OneYTruth.OmegaPTO.FairExact

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}

/-! Finite trees over the actual permanent-name order. The argument
does not assume the mountain sentinel. Its two numerical payments
come directly from the upstream positive program. -/
open Table.Ledger

def Down (K : ℕ) (G F : Frame) :=
  ∃ W Z, Nonempty (Edits K 0 F W) ∧ Travel K W Z ∧ Released Z G K

def initial (K r : ℕ) := begin K (2*(r+1)+1) 23

structure Play (K r : ℕ) where
  hold : ℕ→ℕ→Frame→Prop
  root : hold 0 1 (initial K r)
  advance : ∀ ⦃i x F⦄, hold i x F → ∀ y, PTO.Fair.Lt K r y x →
    ∀ j, i≤j → PTO.Fair.birth y≤j → ∃ G, hold j y G ∧ Down K G F

theorem play (K r : ℕ) (a : 0<K) : Nonempty (Play K r) := by
  let p := PTO.Fair.program K r
  let u := PTO.Fair.address K r
  obtain ⟨z⟩ := p.plays
  let form := fun i x F => u.born x≤ i ∧ ∃ G, Nonempty (Edits K 0 F G) ∧
    Bears K (2*(r+1)+1) (z.scene i).m (z.scene i).M (z.embed u i x) G
  refine ⟨form,⟨u.top.le,?_⟩,?_⟩
  · unfold PTO.Positive.Program.Play.embed
    rw [z.start,u.init]
    exact Table.Ledger.begin K (2*(r+1)+1) a
  intro i x F t y l j ij jy
  obtain ⟨xm,B,e,h⟩ := t
  obtain ⟨f,g,d⟩ := z.travel u ij
  have b := z.lt u jy (xm.trans ij) l
  rw [d x xm] at b
  obtain ⟨C,D,v,w,q⟩ := h.lower g b
  obtain ⟨S,k,E,m⟩ := q
  exact ⟨D,⟨jy,D,⟨.refl m.room.strict.toSound⟩,S,k,E,m⟩,B,C,e,v,w⟩

theorem Play.step (z : Play K L) {i x : ℕ} (p : z.hold i x F) (h : PTO.Fair.Lt K L y x) :
    ∃ m G, z.hold m y G ∧ Down K G F :=
  ⟨_,z.advance p y h _ (le_max_left _ _) (le_max_right _ _)⟩

theorem Play.rank (z : Play K L) {i x : ℕ} (p : z.hold i x F) (e : Acc (Down K) F) :
    Ordinal.typein (PTO.Fair.Lt K L) x≤e.rank := by
  induction e generalizing i x with
  | intro F q ih =>
    apply le_of_forall_lt
    intro a h
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj _ (h.trans (Ordinal.typein_lt_type _ x))
    obtain ⟨j,G,v,w⟩ := z.step p ((Ordinal.typein_lt_typein _).mp h)
    exact (ih _ w v).trans_lt (Acc.rank_lt_of_rel _ w)

theorem measure (K r : ℕ) (h : 0<K) (e : Acc (Down K) (initial K r)) :
    OmegaY.PTO.mu K (r+1)≤Order.succ e.rank := by
  obtain ⟨z⟩ := play K r h
  rw [←PTO.Fair.type_eq_mu]
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj _ l
  have p : Ordinal.typein (PTO.Fair.Lt K r) x≤Ordinal.typein (PTO.Fair.Lt K r) 1 := by
    rcases (PTO.Fair.address K r).last x with t|q
    · exact (congrArg _ t).le
    exact ((Ordinal.typein_lt_typein _).mpr q).le
  exact Order.lt_succ_of_le (p.trans (z.rank z.root e))

#print axioms play
#print axioms Play.step
#print axioms measure
end
end YNext.TreeBook
