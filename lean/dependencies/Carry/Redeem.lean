import Carry.Till

/-! The first discarded cell of the private game purchases
a fresh head. Old positions still interpret their entire old table. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Price (old)
variable {r n m b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f g : ℕ → ℕ} {P Q : ℕ × Scores}

theorem front (cu : c<u) (un : u<m) (a : Good r m E) (pay : p<E r c u) :
    ∀ i, i<r → c<update r E c u r p i c u := by
  intro i ir
  have e := a.2.2 ir le_rfl cu un (by omega)
  have v := (a.2.1 ir).diag (cu.trans un)
  rw [Priority.formula ir.le le_rfl,if_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _),
    if_pos cu,e,Prices.cap,if_pos ir,row,if_pos ir,Nat.sub_sub_self cu.le,v]
  unfold Price.liftPrice;split <;> omega

theorem Till.take (h : Till r m E t w (n,D) f) (bn : b<n) :
    let y := f b
    let U := update r E t y r 0
    let j := m+(y-t)
    Kept r m E j U ∧ Map r m j E U (old t y) ∧ Fund r j U t y (b,D) ∧
      ∀ i, i<r → t<U i t y := by
  have tb := h.inside b
  have jb := h.fits.inside bn
  have pay := h.edge bn
  have z := h.fits.tgt
  have u := raw z tb jb le_rfl pay
  refine ⟨.step .refl tb jb (Nat.lt_succ_self _) pay (.inl rfl),u,⟨f,?_,h.lo,le_rfl,
    jb.le.trans (Nat.le_add_right ..),?_⟩,front tb jb z pay⟩
  · refine ⟨h.fits.mono,jb.le.trans (Nat.le_add_right ..),h.fits.src.trim bn.le,u.tgt,?_,?_⟩
    · intro i x y p hi xy yn v
      rw [keep tb (h.fits.mono yn)]
      exact h.fits.read hi xy (yn.trans bn) v
    intro x y xy yn
    rw [keep tb (h.fits.mono yn)]
    exact h.fits.top xy (yn.trans bn)
  intro x xb
  rw [keep tb (h.fits.mono xb)]
  exact h.edge (xb.trans bn)

theorem redeem (h : Fund r m E t w P) (q : test r Q P) :
    ∃ z G g, Kept r m E z G ∧ Map r m z E G g ∧ (∀ x, x<t → g x=x) ∧
      t<g t ∧ Fund r z G t (g t) Q ∧ ∀ i, i<r → t<G i t (g t) := by
  obtain ⟨f,d⟩ := h
  obtain ⟨a,v,l⟩ := q
  obtain ⟨b,V,s,k,y,rep,fix,big⟩ := d.run v
  obtain ⟨pay,newMap,live,link⟩ := big.take l
  have lt := big.inside Q.1
  refine ⟨_,_,old t (k Q.1) ∘ s,Clock.trans y pay,rep.trans newMap,?_,?_,?_,?_⟩
  · intro x xt;rw [Function.comp_apply,fix _ xt.le,Price.old_of_lt xt]
  · rw [Function.comp_apply,fix _ le_rfl,Price.old_cut lt];exact lt
  · rw [Function.comp_apply,fix _ le_rfl,Price.old_cut lt];exact live
  rw [Function.comp_apply,fix _ le_rfl,Price.old_cut lt];exact link

#print axioms redeem
end OneY.PairPTO.Window.Relax.Pocket
