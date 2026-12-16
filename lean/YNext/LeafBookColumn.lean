import YNext.LeafBookPush

namespace YNext.TreeBook.Table.Ledger
open OmegaY
open OmegaY.PTO (Table Word Price old old_lt old_ge old_strict old_cut Stem stem_bump bump_degree bump_coeff_same)
open OmegaY.PTO.Table hiding Ledger Start InBand ticket_complete
open Row (bump)
open scoped Classical
noncomputable section
variable {F G : Frame} {K r n k i x y z a c u v L : ℕ} {M : Table K} {j l b : Fin K}
  {s t H : Word K} {D : Ledger F r n M} {E : Ledger G r n M}

namespace Paid
variable (pay : Payment r n M c u k H) (lastKey : b.val+1=K)
    (v₀ : Stroke F G K (D.C c).val (D.C u).val (D.row k H c b))
    (d₀ : D.Disciplined) (rights : D.Prepared k c u H)
local notation "W" => v₀.change
local notation "E₀" => d₀.push W


def point (x : ℕ) : Fin G.width :=
  if x<u then v₀.left (D.C x) else v₀.change.col (D.C (x-(u-c)))

theorem left (q : x<u) : point v₀ x=v₀.left (D.C x) := if_pos q

theorem root : v₀.change.col (D.C c)=v₀.joint := v₀.root _ rfl

theorem mono {x y : Fin F.width} (l : x<y) : v₀.change.col x<v₀.change.col y :=
  v₀.change.mono l y.isLt

theorem loc {x y : Fin F.width} (l : v₀.change.col x<v₀.change.col y) : x<y := by
  by_contra! h
  rcases h.lt_or_eq with g|g
  · exact l.not_gt (mono v₀ g)
  exact l.ne (congrArg _ g.symm)

include pay in
theorem aged (x : ℕ) : point v₀ (old c u x)=v₀.change.col (D.C x) := by
  rcases lt_or_ge x c with l|l
  · rw [old_lt l,left v₀ (l.trans pay.cu),v₀.old_left (x:=D.C x) (D.pos l (pay.cu.trans pay.un))]
  have := pay.cu
  rw [old_ge l,point,if_neg (by omega : ¬x+(u-c)<u),Nat.add_sub_cancel]

include pay in
theorem pos (xy : x<y) (yn : y<n+(u-c)) : point v₀ x<point v₀ y := by
  rcases lt_or_ge y u with l|l
  · rw [left v₀ (xy.trans l),left v₀ l]
    exact D.pos xy (l.trans pay.un)
  obtain ⟨z,h,t,rfl⟩ := tail_old pay.cu l yn
  rw [aged pay v₀]
  rcases lt_or_ge x u with g|g
  · rw [left v₀ g]
    have u₀ : v₀.left (D.C x)<v₀.joint := D.pos g pay.un
    rcases h.eq_or_lt with rfl|q
    · rw [root];exact u₀
    rw [←root] at u₀
    exact u₀.trans (mono v₀ (D.pos q t))
  obtain ⟨a,_,_,rfl⟩ := tail_old pay.cu g (xy.trans yn)
  rw [aged pay v₀]
  exact mono v₀ (D.pos ((old_strict c u).lt_iff_lt.mp xy) t)

include lastKey in
def port : Junction F G (D.beta k H c b) (D.C c) (D.C u) :=
  (D.last_beta lastKey).symm ▸ v₀.junction rfl rfl

theorem port_root : (port lastKey v₀).j=v₀.joint := by
  exact Fin.ext (port lastKey v₀).cut

theorem constant : D.Fixed E₀ c :=
  d₀.stationary W c (fun _ p => v₀.stationary p)

#print axioms aged
#print axioms pos
end Paid
end
end YNext.TreeBook.Table.Ledger
