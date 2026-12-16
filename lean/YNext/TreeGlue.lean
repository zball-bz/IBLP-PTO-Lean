import YNext.TreeCompose

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G H : Frame} {x y z w c u p q n m d j i k l K L : ℕ} {a b s t r α β : Row}
open OmegaY.PTO (old old_lt old_ge old_cut old_strict)
open Row (bump)
namespace Align
variable (P : Align F H K c u b b)
local notation "D" => paste F H c u b
local notation "f" => OmegaY.PTO.old c u
include P


theorem joined (h : (D).arrow s x z) (g : (D).arrow t y z) (v : x<y)
    (q : Blocked ((D).leaves y) t s) : (D).arrow s x y ∧ (D).arrow s y z := by
  rcases lt_or_ge z u with a|a
  · have b := (P.shape g).1.trans a
    rw [left_leaf b] at q
    have r := P.orig.common ((left a).mp h) ((left a).mp g) v q
    exact ⟨(left b).mpr r.1,(left a).mpr r.2⟩
  obtain ⟨z,l,rfl⟩ := P.tail_pos a
  rcases P.division y with ⟨y,rfl⟩|⟨e,j⟩
  · have w := (P.right _ _).mp g
    rw [P.right_leaf] at q
    rcases P.division x with ⟨x,rfl⟩|⟨k,m⟩
    · have r := P.edit.carry.target.common ((P.right _ _).mp h) w ((old_strict _ _).lt_iff_lt.mp v) q
      exact ⟨(P.right _ _).mpr r.1,(P.right _ _).mpr r.2⟩
    have cy : c≤y := by
      by_contra! n
      rw [old_lt n] at v
      exact n.not_ge (k.trans v.le)
    obtain ⟨p,d,r⟩ := (P.cross k m l).mp h
    have u₀ : H.arrow s c z :=
      r.resolve_left (fun e => ((P.edit.carry.target.shape w).1.not_ge (e.symm.trans_le cy)))
    refine ⟨(P.cross k m cy).mpr ⟨p,d,?_⟩,(P.right _ _).mpr ?_⟩
    · rcases cy.eq_or_lt with rfl|cy
      · exact .inl rfl
      exact .inr (P.edit.carry.target.common u₀ w cy q).1
    rcases cy.eq_or_lt with rfl|cy
    · exact u₀
    exact (P.edit.carry.target.common u₀ w cy q).2
  obtain ⟨p,d,r⟩ := (P.cross e j l).mp g
  rw [left_leaf j] at q
  rcases lt_or_ge x c with k|k
  · obtain ⟨p₀,t₀,v₀,w⟩ := P.corner k e (P.left_corner k h) p d r q
    exact ⟨(left j).mpr p₀,(P.cross e j l).mpr ⟨t₀,v₀,w⟩⟩
  obtain ⟨u₀,v₀,w⟩ := (P.cross k (v.trans j) l).mp h
  have b := P.orig.common u₀ p v q
  exact ⟨(left j).mpr b.1,(P.cross e j l).mpr ⟨b.2,v₀,w⟩⟩

theorem domain (h : x<(D).width) :
    (x<u ∧ x<F.width) ∨ ∃ y, y<H.width ∧ x=f y := by
  rcases lt_or_ge x u with l|l
  · exact .inl ⟨l,l.trans P.uw⟩
  obtain ⟨y,c,rfl⟩ := P.tail_pos l
  rw [old_ge c] at h
  exact .inr ⟨y,(Nat.lt_of_add_lt_add_right h).trans_eq P.edit.width.symm,rfl⟩

theorem ordered : (D).Ordered := by
  refine ⟨?_,?_,fun _ _ _ => P.shape,fun _ _ _ _ => P.lower,
    fun _ _ _ _ => P.compose,fun _ _ _ _ _ => P.joined⟩
  · intro x t h v
    rcases P.domain h with ⟨l,r⟩|⟨y,p,rfl⟩
    · exact P.orig.positive r ((left_in l).mp v)
    exact P.edit.carry.target.positive p ((P.right_in _).mp v)
  intro x t h v
  rcases P.domain h with ⟨l,r⟩|⟨y,p,rfl⟩
  · exact P.orig.bounded r ((left_in l).mp v)
  exact (P.edit.carry.target.bounded p ((P.right_in _).mp v)).trans_eq P.edit.carry.limit

omit P in
theorem adj_of {i : ℕ} (p : G.leaves i=F.leaves x) (l : G.limit=F.limit)
    (v : Adj F x a d) : Adj G i a d :=
  ⟨⟨by rw [In,p];exact v.leaf,fun _ h => v.stop (by rw [In] at h ⊢;rwa [p] at h)⟩,
    v.next.imp (fun h => by rw [In,p];exact h) (fun h => h.trans l.symm)⟩

theorem sound : Sound D K := by
  refine ⟨P.ordered,?_,?_,?_⟩
  · intro x h
    rcases P.domain h with ⟨l,r⟩|⟨y,p,rfl⟩
    · exact (left_in l).mpr (P.orig.first r)
    exact (P.right_in _).mpr (P.edit.carry.target.first p)
  · intro x t j h v g
    rcases P.domain h with ⟨l,r⟩|⟨y,p,rfl⟩
    · exact P.orig.height r ((left_in l).mp v) g
    exact P.edit.carry.target.height p ((P.right_in _).mp v) g
  intro x t h v
  rcases P.domain h with ⟨l,r⟩|⟨y,p,rfl⟩
  · obtain ⟨d,b,k⟩ := P.orig.follow r ((left_in l).mp v)
    exact ⟨_,b,adj_of (left_leaf l) rfl k⟩
  obtain ⟨d,b,k⟩ := P.edit.carry.target.follow p ((P.right_in _).mp v)
  exact ⟨_,b,adj_of (P.right_leaf _) P.edit.carry.limit.symm k⟩

#print axioms joined
#print axioms sound

end Align
end
end YNext.TreeBook
