import YNext.TreeTriangle

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open Row (bump)
namespace Push
variable (p₀ : Push F K c a l)
local notation "G" => extend F c a l
local notation "M" => move F c a l
local notation "B" => Branch F c a
include p₀


omit p₀ in
theorem new_bump (h : a≤s) : M x (bump s d)=bump (M x s) d := by
  by_cases u : B x
  · rw [act u,act u,skip_bump h]
  rw [keep u,keep u]

omit p₀ in
theorem small_leaf (t : In F x s) (v : s≤a) : In G x s := by
  rcases v.lt_or_eq with q|q
  · exact info.mpr (.inr ⟨_,t,before q⟩)
  subst s;exact source_leaf t

theorem tail (u : Tail F x s d) : Tail G x (M x s) d := by
  refine ⟨mapped u.leaf,?_⟩
  intro t e g
  rcases info.mp e with ⟨q,rfl⟩|⟨r,h,rfl⟩
  · have y := (weak _ _ _ _ _ _).trans_lt g
    rw [before y];exact u.stop (p₀.valid q).2 y
  have q := (mono _ _ _ _ _).lt_iff_lt.mp g
  rcases lt_or_ge s a with y|y
  · rw [before y];exact (u.stop h q).trans (weak _ _ _ _ _ _)
  rw [←new_bump y]
  exact (mono _ _ _ _ _).monotone (u.stop h q)

theorem adjacent (u : Adj F x s d) : Adj G x (M x s) d := by
  refine ⟨p₀.tail u.toTail,?_⟩
  by_cases b : B x
  · rcases lt_or_ge s a with h|h
    · rw [before h]
      have z := u.stop (p₀.valid b).2 h
      exact u.next.imp (fun v => small_leaf v z) id
    rw [←new_bump h]
    exact u.next.imp mapped (fun y => unchanged (p₀.cap.trans_eq y.symm) |>.trans y)
  rw [keep b]
  exact u.next.imp (fun v => info.mpr (.inr ⟨_,v,keep b⟩)) id

theorem fresh (h : B x) : Adj G x a l := by
  have t := p₀.valid h
  refine ⟨⟨source_leaf t.2,?_⟩,.inl (info.mpr (.inr ⟨_,t.2,(act h).trans (skip_at _ _)⟩))⟩
  intro s y u
  rcases info.mp y with ⟨_,e⟩|⟨r,b,e⟩
  · exact (u.ne e.symm).elim
  rw [act h] at e
  rcases lt_or_ge r a with g|g
  · rw [skip_low g] at e
    exact (u.not_ge (e.symm.trans_le g.le)).elim
  exact (skip_upper g).trans_eq e

theorem sound : Sound G K := by
  refine ⟨p₀.ordered,?_,?_,?_⟩
  · intro x q
    exact small_leaf (p₀.base.first q) (p₀.base.positive p₀.source p₀.room.leaf)
  · intro x s i q v h
    rcases info.mp v with ⟨m,e⟩|⟨r,t,e⟩
    · exact e.symm ▸ p₀.base.height q (p₀.valid m).2 h
    have b := p₀.base.height q t h
    rw [←e,move]
    split
    · rw [skip_coeff _ _ _ (p₀.height.trans h),b]
    exact b
  intro x s q v
  rcases info.mp v with ⟨m,e⟩|⟨r,t,e⟩
  · exact ⟨l,p₀.height.le,e.symm ▸ p₀.fresh m⟩
  obtain ⟨d,b,h⟩ := p₀.base.follow q t
  exact ⟨d,b,e ▸ p₀.adjacent h⟩

#print axioms adjacent
#print axioms sound

end Push
end
end YNext.TreeBook
