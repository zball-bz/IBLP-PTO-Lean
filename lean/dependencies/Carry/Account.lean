import Carry.PocketCopy

/-! The abstract meter can be changed into a private copy of any
guarded game of sufficient rank. The copy in every gap participates
in every exceptional payment. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Budget (S)
open Ordinal
variable {r n m H b c u k i j x y z p l q t w v : ℕ} {D E F G : Scores}
  {f a : ℕ → ℕ} {P Q : ℕ × Scores}
  {I : Type} {L : I → I → Prop} {s d : I}

theorem process (g : Meter.Script L r s n D d b F)
    (h : Safe r n m D E P) (u : Acc L s) (p : Acc (test r) P) (l : u.rank≤p.rank) :
    ∃ z G Q, ∃ a : Acc L d, ∃ v : Acc (test r) Q,
      Kept r m E z G ∧ Safe r b z F G Q ∧ a.rank≤v.rank := by
  induction g with
  | refl => exact ⟨_,_,_,u,p,.refl,h,l⟩
  | more _ cu un kr pay act ih =>
    obtain ⟨_,_,_,j,k,b,y,f⟩ := ih
    rcases act with g|⟨rfl,t⟩
    · obtain ⟨_,op,rank⟩ := Meter.debit k ((j.rank_lt_of_rel g).trans_le f)
      obtain ⟨_,_,t,e⟩ := y.pay cu un kr pay (.inl op)
      exact ⟨_,_,_,j.inv g,k.inv op,Clock.trans b t,e,rank⟩
    obtain ⟨_,_,q,e⟩ := y.pay cu un kr pay (.inr ⟨rfl,t⟩)
    exact ⟨_,_,_,j,k,Clock.trans b q,e,f⟩

theorem dominated {x : Meter.State I} {a : ℕ × Scores}
    (u : Acc (Meter.move L r) x) (v : Acc (test r) a)
    (h : Safe r x.2.1 a.1 x.2.2 a.2 P)
    (d : Acc L x.1) (p : Acc (test r) P) (l : d.rank≤p.rank) :
    u.rank≤v.rank := by
  induction u generalizing P a with
  | intro x z ih =>
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    rintro ⟨y,q⟩
    obtain ⟨i,f,e⟩ := q
    obtain ⟨m,F,Q,j,k,t,w,b⟩ := process f h d p l
    obtain ⟨v',vm,ctrl⟩ := w.trim e
    have rel : test r (v',F) a := ⟨m,t,vm⟩
    exact Order.succ_le_iff.mpr
      ((ih y ⟨i,f,e⟩ (v.inv rel) ctrl j k b).trans_lt (v.rank_lt_of_rel rel))

/-- Widen an initialization to place a guard clock of width b in
each pocket. The letter H denotes the cap, here strictly positive. -/
def dilate (b x : ℕ) := (b+1)*x
theorem dilate_mono (b : ℕ) : StrictMono (dilate b) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h (Nat.zero_lt_succ _)

theorem embeds (s : StrictMono f) (e : f n≤m) :
    Map r n m (Cap.seed r H) (Cap.seed r H) f := by
  refine ⟨s,e,Neighbour.cap_good ..,Neighbour.cap_good ..,?_,?_⟩
  · intro i x y p ir _ _ q
    rw [Cap.seed,if_pos ir] at q ⊢
    exact Nat.lt_succ_of_le (s.monotone (by omega))
  intro x y xy _
  have l := s.id_le x
  simp only [Cap.seed,if_neg (Nat.lt_irrefl _),s.injective.eq_iff]
  exact min_le_min (Nat.succ_le_succ l) le_rfl

theorem startTill (hp : 0<H) (xb : x≤n) (b : ℕ) :
    Fund r (dilate b (S 0 n)) (Cap.seed r H) (dilate b (slot 0 x)) (dilate b (S 0 x))
      (b,Cap.seed r H) := by
  let t := dilate b (slot 0 x)
  let f := fun i => t+1+i
  have s : StrictMono f := fun _ _ h => Nat.add_lt_add_left h _
  have top : f b=dilate b (S 0 x) := by
    change (b+1)*(2*x)+1+b=(b+1)*(2*x+1)
    rw [Nat.mul_succ];omega
  have l := (dilate_mono b).monotone ((Budget.SE (B:=0)).mpr xb)
  refine ⟨f,embeds s (top.trans_le l),show t<t+1+0 by omega,top.le,l,?_⟩
  intro i _
  simp only [Cap.seed,if_neg (Nat.lt_irrefl r)];split <;> omega

theorem initial (hp : 0<H) (a : Good r n D) (v : Priority.Below r n D (Cap.seed r H))
    (b : ℕ) :
    Safe r n (dilate b (S 0 n)) D (Cap.seed r H) (b,Cap.seed r H) := by
  refine ⟨_,_,⟨le_rfl,a,Neighbour.cap_good ..,?_,?_⟩,embeds (dilate_mono b) le_rfl,
    fun _ l => startTill hp l b⟩
  · intro i ir;exact Budget.full le_rfl (fun _ _ p q => a.1 ir.le p q)
      (fun _ _ => by simp [Cap.seed,ir])
  intro x y xy yn
  have g := (embeds (H:=H) (r:=r) (n:=n) (Budget.mono 0) le_rfl)
  exact (v le_rfl xy yn).trans (g.top xy yn)

#print axioms dominated
#print axioms initial
end OneY.PairPTO.Window.Relax.Pocket
