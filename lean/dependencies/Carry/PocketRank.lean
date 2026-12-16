import Carry.Account
import Carry.PowerRank

/-! At a width of at least three, ANY meter of rank below
the same-width guarded rank is absorbed, with no increase in width. -/
namespace OneY.PairPTO.Window.Relax.Pocket
open Neighbour (Good)
open Ordinal
variable {r n m H K b : ℕ} {D E : Scores} {P Q : ℕ × Scores}
  {I : Type} {L : I → I → Prop} {s d : I}

theorem capAcc (r H n : ℕ) : Acc (test r) (n,Cap.seed r H) := by
  rw [← Priority.all_test]
  exact Cap.frame true r H n

theorem inside (r H n : ℕ) : (capAcc r H n).rank < fixed r (H+2) :=
  (Priority.shiftRank (Priority.all_test r).symm _ (Cap.frame true r H n)).trans_lt
    ((Cap.less true _ _ _).trans_eq (Priority.original r _))

theorem limit (r H : ℕ) : fixed r (H+2)=⨆ n, (capAcc r H n).rank := by
  rw [finite,Cap.normal_lub]
  congr 1;funext n
  exact Priority.shiftRank (Priority.all_test r) (Cap.frame true r H n) _

theorem stock (h : Acc L s) (a : h.rank<fixed r (H+2)) :
    ∃ b, h.rank≤(capAcc r H b).rank := by
  rw [limit] at a
  obtain ⟨b,v⟩ := Ordinal.lt_iSup_iff.mp a
  exact ⟨_,v.le⟩

theorem child {a : Meter.State I} (hp : 0<H) (hk : K≤H)
    (p : step r a.2 (start (K+2))) (h : Acc L a.1) (e : h.rank<fixed r (H+2))
    (u : Acc (Meter.move L r) a) :
    u.rank < fixed r (H+2) := by
  obtain ⟨b,f⟩ := stock h e
  have q := p
  rw [←Priority.all_free] at q
  have v := (Cap.after q).2
  have g : Good r a.2.1 a.2.2 := by
    obtain ⟨_,_,_,d,w,eq⟩ := p
    rw [eq]
    exact (Meter.good (Neighbour.good ..) d).trim w.le
  have l : Priority.Below r a.2.1 a.2.2 (Cap.seed r H) := by
    intro i x y ir xy yn
    refine (v ir xy yn).trans ?_
    unfold Cap.seed;split_ifs <;> omega
  have y := initial hp g l b
  exact (dominated u (capAcc r H _) y h _ f).trans_lt (inside ..)

theorem same (r H : ℕ) (hp : 0<H) (h : Acc L s) (e : h.rank<fixed r (H+2)) :
    Meter.rank L r (H+2) s=fixed r (H+2) := by
  have v := Meter.access (L:=L) (acc r (H+2)) s
  refine le_antisymm ?_ (Meter.lower_bound v (accTest (acc r (H+2))))
  change v.rank≤_
  rw [Acc.rank_eq v,Ordinal.iSup_le_iff]
  rintro ⟨a,p⟩
  have q := Meter.proj p
  have w := v.inv p
  obtain ⟨b,f,z⟩ := p
  obtain ⟨t,j⟩ := Meter.charge f h
  have l := j.elim (fun x => x.le) fun x => x.1.le
  exact Order.succ_le_iff.mpr (child hp le_rfl q t (l.trans_lt e) w)

theorem sameY (r H : ℕ) (hp : 0<H) (h : Acc L s)
    (e : h.rank<roundRank (Nat.zero_lt_succ r) (H+2)) :
    Meter.rank L r (H+2) s=roundRank (Nat.zero_lt_succ r) (H+2) := by
  rw [←finite] at e ⊢
  exact same _ _ hp h e

theorem triangle (r H m : ℕ) (hp : 0<H) (l : m<H+2) :
    Meter.entry r (H+2) m=fixed r (H+2) := by
  apply same r H hp (accTest (acc r m))
  change fixed r m<_
  rw [finite,finite]
  exact roundRank_strict _ l

theorem digits (hr : 0<r) (hp : 0<H) (h : Acc L s)
    (e : h.rank<rho (powerWord (r+1) (H+1))) :
    Meter.rank L r (H+2) s=rho (powerWord (r+1) (H+1)) := by
  rw [←Cap.fixed_power hr H] at e ⊢
  exact same _ _ hp h e

#print axioms child
#print axioms sameY
#print axioms triangle
#print axioms digits
end OneY.PairPTO.Window.Relax.Pocket
