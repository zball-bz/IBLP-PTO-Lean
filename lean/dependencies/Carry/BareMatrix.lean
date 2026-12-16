import Carry.BareRename

/-! A single literal Δ₀ matrix in the language of membership.
The free slots 0,1 are the request and candidate. Parameters in
slots 2,3,4 are the height, head and final block index. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


namespace Syntax
open Parse Levels.History Val.Bounded
variable {D : (U → Prop) → Prop} {ζ : ℕ → U → Prop} {σ : ℕ → U}

def probes (i : ℕ) : ℕ := if i=17 then 2 else if i=23 then 4 else if i=29 then 0 else 5
def record (i : ℕ) : ℕ := if i=0 then 5 else if i=1 then 6 else 7
theorem probes_lt (i : ℕ) : probes i<8 := by unfold probes;split_ifs <;> decide
theorem record_lt (i : ℕ) : record i<8 := by unfold record;split_ifs <;> decide

def test : Formula := .and (over probes 8 initialChart) (over record 8 (Levels.history Truth.checks))
theorem test_small : Matrix true test :=
  .both (small probes (by decide) prefixM) (small record (by decide) (Levels.Syntax.history_matrix _))

theorem test_read (H : HeadData V) (e : RoomFor H (σ 1)) (f : σ 2=H.height)
    (a : Mem V (σ 4) (σ 1)) (b : Mem V (σ 0) (σ 1))
    (t : Mem V (σ 5) (σ 1)) (h : Mem V (σ 6) (σ 1)) (d : Mem V (σ 7) (σ 1)) :
    test.Real V D σ ζ ↔ Present V (σ 1) H.height (σ 4) (σ 0) (σ 5) ∧ Runs V (σ 5) (σ 6) (σ 7) := by
  let τ (i : ℕ) : Inside V (σ 1) := ⟨σ (probes i),by
    unfold probes
    split_ifs <;> first | assumption | exact f.symm ▸ e.2.2⟩
  let η (i : ℕ) : Inside V (σ 1) := ⟨σ (record i),by unfold record; split_ifs <;> assumption⟩
  rw [test,Real,read (τ:=τ) prefixM (by decide) probes_lt rfl (fun _ => rfl),
    read (τ:=η) (Levels.Syntax.history_matrix _) (by decide) record_lt rfl (fun _ => rfl),
    EdgeCode.Sat,chart_real,EdgeCode.Sat,Levels.history_real (Truth.checked _)]
  have r := local_iff H e.1 e.omega (τ 17) (τ 23) (τ 29) (τ 0)
  change _ ↔ Present V (σ 1) (σ 2) (σ 4) (σ 0) (σ 5) at r
  rw [f] at r
  exact and_congr r (Inside.history H e.1 e.omega e.syn (η 0) (η 1) (η 2))

def within : Formula :=
  .and (every 5 1 (every 6 5 (bel 6 1))) (.and (every 5 3 (bel 5 1)) (bel 2 1))

theorem within_small : Matrix true within :=
  .both (every_small (by decide) (every_small (by decide) (.mem _ _)))
    (.both (every_small (by decide) (.mem _ _)) (.mem _ _))

theorem within_real (H : HeadData V) (e : σ 2=H.height) (f : σ 3=H.carrier) :
    within.Real V D σ ζ ↔ RoomFor H (σ 1) := by
  simp (disch := decide) only [within,RoomFor,PacketTower.Below,Head.Trans,Real,bel,Mem,
    every_real,update_self,update_of_ne,e,f]

def ask : Formula :=
  .and within (.and (bel 4 1) (.and (bel 0 1)
    (Thin.bounded 5 1 (Thin.bounded 6 1 (Thin.bounded 7 1 test)))))

theorem ask_small : Matrix true ask :=
  .both within_small (.both (.mem _ _) (.both (.mem _ _)
    (.bd _ _ (by decide) (.bd _ _ (by decide) (.bd _ _ (by decide) test_small)))))

theorem ask_free {i} (h : ask.free false i) : i<5 := by
  have q (k : test.free false i) : i<8 :=
    k.elim (free_at probes probes_lt (by decide)) (free_at record record_lt (by decide))
  simp only [ask,within,every,Thin.bounded,bel,free,true_and,forall_const] at h
  by_cases e : test.free false i
  · specialize q e
    omega
  simp [e] at h
  omega

theorem correct (H : HeadData V) (e : σ 2=H.height) (f : σ 3=H.carrier) :
    ask.Real V D σ ζ ↔ Ask H (σ 4) (σ 0) (σ 1) := by
  rw [ask,Real,within_real H e f]
  have eq (t h d : U) (s : RoomFor H (σ 1)) (i : Mem V (σ 4) (σ 1)) (j : Mem V (σ 0) (σ 1))
      (mt : Mem V t (σ 1)) (mh : Mem V h (σ 1)) (md : Mem V d (σ 1)) :
      test.Real V D (update (update (update σ 5 t) 6 h) 7 d) ζ ↔
        Present V (σ 1) H.height (σ 4) (σ 0) t ∧ Runs V t h d := by
    let v := update (update (update σ 5 t) 6 h) 7 d
    have r := test_read (D:=D) (ζ:=ζ) (σ:=v) H
      (by simpa [v] using s) (by simpa [v] using e) (by simpa [v] using i)
      (by simpa [v] using j) (by simpa [v] using mt) (by simpa [v] using mh) (by simpa [v] using md)
    simpa [v] using r
  change (RoomFor H (σ 1) ∧ Mem V (σ 4) (σ 1) ∧ Mem V (σ 0) (σ 1) ∧
    ∃ t, Mem V t (σ 1) ∧ ∃ h, Mem V h (σ 1) ∧ ∃ d, Mem V d (σ 1) ∧
      test.Real V D (update (update (update σ 5 t) 6 h) 7 d) ζ) ↔ _
  constructor
  · rintro ⟨s,i,j,t,mt,h,mh,d,md,l⟩
    obtain ⟨u,v⟩ := (eq t h d s i j mt mh md).mp l
    exact ⟨t,mt,⟨s,i,j,mt,u⟩,h,mh,d,md,s,mt,mh,md,v⟩
  rintro ⟨t,mt,⟨s,i,j,_,u⟩,h,mh,d,md,_,_,_,_,v⟩
  exact ⟨s,i,j,t,mt,h,mh,d,md,(eq t h d s i j mt mh md).mpr ⟨u,v⟩⟩

end Syntax
#print axioms Syntax.ask_small
#print axioms Syntax.correct
end OmegaY.PTO.Gap.Thin.Bare.Reglue
