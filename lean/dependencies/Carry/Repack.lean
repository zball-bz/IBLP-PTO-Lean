import Carry.Coupons

/-! Contract groups to their head and semantic column after payment. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Budget (S Track tile)
variable {r n m B b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f g : ℕ → ℕ} {P Q : ℕ × Scores}

def pick (B p : ℕ) := slot B (p/2)+(B+1)*(p%2)

theorem pickHead (B x : ℕ) : pick B (2*x)=slot B x := by simp [pick]
theorem pickReal (B x : ℕ) : pick B (S 0 x)=S B x := by
  unfold pick
  rw [show S 0 x/2=x by unfold S;omega,show S 0 x%2=1 by unfold S;omega,Nat.mul_one]
  rfl
theorem pickPlus (B x : ℕ) : pick B (S 0 x+1)=S B x+1 := by
  rw [show S 0 x+1=2*(x+1) by unfold S;omega,pickHead,slot,Nat.mul_succ,S];omega

theorem pickMono (B : ℕ) : StrictMono (pick B) := by
  apply strictMono_nat_of_lt_succ
  intro p
  obtain ⟨x,e⟩ : ∃ x,p=2*x ∨ p=S 0 x := ⟨p/2,by unfold S;omega⟩
  rcases e with rfl|rfl
  · rw [pickHead,show 2*x+1=S 0 x by rfl,pickReal,width];omega
  rw [pickReal,pickPlus];omega

theorem pickTile (B x : ℕ) (_t1 : t≤1) :
    pick B (S 0 x+tile 0 t)=S B x+tile 0 t := by
  unfold tile;split
  · simp [pickReal]
  exact pickPlus B x

theorem shrink (h : Track B 0 r n D E) :
    Track 0 0 r n D (pull r E (pickMono B)) := by
  have s := pickMono B
  have z := isGood s (pickReal B n).le h.tgt
  refine ⟨le_rfl,h.src,z,?_,?_⟩
  · intro i ir
    have a := h.bands ir
    refine ⟨?_,?_,?_,?_⟩
    · intro x j xn j0
      rw [show j=0 by omega,low _ ir,pickReal,show pick B 0=0 by simp [pick,slot]]
      exact a.pin xn (Nat.zero_le B)
    · intro x y xy yn p
      rw [low _ ir,pickReal,pickReal,show pick B 0=0 by simp [pick,slot]]
      exact a.pos xy yn p
    · intro x y t xy yn p t1 lt
      have e : pick B (S 0 x+t)=S B x+t := by
        rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
        · simp [pickReal]
        exact pickPlus _ _
      have l := s.monotone lt
      rw [e,pickReal] at l
      rw [low _ ir,e,pickReal]
      exact a.pair xy yn p (by omega) l
    intro a' x y t ax xy yn b t1 p
    rw [low _ ir,pickReal,pickReal,pickTile _ _ t1]
    exact a.read ax xy yn b t1 p
  intro x y xy yn
  rw [last,pickReal,pickReal]
  exact le_min ((h.src.1 le_rfl xy yn).trans (Nat.succ_le_succ ((Budget.mono 0).id_le x)))
    (h.last xy yn)

structure Bank (r B b n m : ℕ) (D E : Scores) (P : ℕ × Scores) (V : Scores) (f : ℕ → ℕ) :
    Prop where
  model : Track B b r n D V
  link : Map r (S B n) m V E f
  fund : ∀ ⦃x⦄, x≤n → Fund r m E (f (slot B x)) (f (S B x)) P

def Safe (r n m : ℕ) (D E : Scores) (P : ℕ × Scores) :=
  ∃ V f, Bank r 0 0 n m D E P V f

theorem Bank.pack (h : Bank r B 0 n m D E P F f) : Safe r n m D E P := by
  have a := projection (pickMono B) (pickReal B n).le h.link.src
  refine ⟨_,_,shrink h.model,a.trans h.link,?_⟩
  intro x xn
  rw [Function.comp_apply,Function.comp_apply,pickReal,show slot 0 x=2*x by rfl,pickHead]
  exact h.fund xn

theorem Safe.trim (h : Safe r n m D E P) (d : b<n) :
    ∃ z, z<m ∧ Safe r b z D E P := by
  obtain ⟨V,f,a⟩ := h
  refine ⟨f (S 0 b),a.link.inside (Budget.SL.mpr d),V,f,a.model.trim d.le,
    a.link.trim (Budget.SE.mpr d.le) (a.link.inside (Budget.SL.mpr d)).le le_rfl,?_⟩
  intro x xb
  obtain ⟨g,t⟩ := a.fund (xb.trans d.le)
  have v := a.link.mono.monotone ((Budget.SE (B:=0)).mpr xb)
  refine ⟨g,t.fits.trim le_rfl (a.link.inside (Budget.SL.mpr d)).le (t.hi.trans v),
    t.lo,t.hi,v,?_⟩
  exact fun _ l => t.edge l

#print axioms shrink
#print axioms Bank.pack
end OneY.PairPTO.Window.Relax.Pocket
