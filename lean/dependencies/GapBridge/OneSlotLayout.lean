import GapBridge.OneSlotIssue

/-!
Track the single top slot through the original finite constructions.
Adapted from OneY/PairPTO/{Layout,Simulation,Sentinel,Replay}.lean in Phyrion1343/WO-PTO-Lean
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Only the bottom row can be used on the highest band.
-/
namespace OneY.PairPTO
open Components Scores Migration Source
namespace Layout
variable {r n z c u k θ : Nat} {M T : Prices} {D : Scores}
  {C : Nat → Nat} {A : Activity}
theorem prepare_low (H : Layout r n z M D C T (live n M)) (src : M.Valid r n)
    (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n) (hk : k < r)
    (pay : θ+1 ≤ M k c u) :
    ∃ w E e U B, SingleTop (r+2) z D w E e ∧ Layout r n w M E (e ∘ C) U B ∧
      ∀ p, θ = p+1 → B k p c := by
  have laws : ∀ {i}, i < r → Laws n (M i) :=
    fun hi => ⟨(src.layer hi).bound,(src.layer hi).same⟩
  have val : M k c u = M k c u - 1 + 1 := by omega
  rcases prepare_control (laws hk) hcu hu val (show θ ≤ M k c u - 1 by omega)
      with ready | ⟨p,q,hθ,missing,par,ready⟩
  · exact ⟨z,D,id,T,live n M,.refl,H,ready⟩
  have bq := par.ticket.bounds
  obtain ⟨w,E,e,x,y,p0,fresh,pack⟩ :=
    (H.service hk par.ticket).issue_low v (by omega) H.inc par.greater (by omega)
  let U : Prices := fun i => if i = k then issue n (M k) (T k) e (T k q c)
    else fun a b => e (T i a b)
  let B : Activity := fun i => if i = k then Prepared n (M k) p c else Ticket n (M i)
  refine ⟨w,E,e,U,B,p0,⟨fun a b => fresh.prep.strict (H.inc a b),
    fun h => (H.semantic h).preserve v (by omega) fresh.prep,?_,?_⟩,?_⟩
  · intro i hi
    by_cases eq : i = k
    · subst i
      simp only [U,B,if_pos rfl]
      exact fresh.realization v (by omega) (H.layer hk) (laws hk) par missing
    · simp only [U,B,if_neg eq]
      exact fresh.prep.realization v (by omega) (H.layer hi) (laws hi)
  · intro i a b hi active
    by_cases eq : i = k
    · subst i
      simp only [B,if_pos rfl] at active
      simp only [U,if_pos rfl]
      rcases active with old | ⟨rfl,conn⟩
      · rw [issue_old old]
        exact (H.service hk old).preserve v (by omega) fresh.prep
      · rw [issue_fresh missing conn]
        exact pack
    · simp only [B,if_neg eq] at active
      simp only [U,if_neg eq]
      exact (H.service hi active).preserve v (by omega) fresh.prep
  · simpa only [B,if_pos rfl] using ready

theorem fire_low (H : Layout r n z M D C T (live n M))
    (src : M.Valid r n) (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n)
    (hk : k < r) (pay : θ+1 ≤ M k c u) :
    let F := Prices.copy M c u k θ
    ∃ w E e C' T', SingleTop (r+2) z D w E e ∧
      Layout r (n+(u-c)) w F E C' T' (live (n+(u-c)) F) ∧
      ∀ x, x < n → C' (Price.old c u x) = e (C x) := by
  obtain ⟨w,E,e,V,B,p,J,ready⟩ := H.prepare_low src v hcu hu hk pay
  obtain ⟨_,K⟩ := J.main src (p.normal.valid v) hcu hu hk pay ready
  have rule := replay_all src (p.normal.valid v) (by omega) J.layer hcu hu hk pay ready
  have s := SingleTop.one (J.inc hcu hu) (J.semantic hu).bound
      (show k+1 < r+2 by omega) rule.1 (.inl (by omega))
  exact ⟨_,_,_,_,_,p.trans s,K,fun _ hx => roles_old J.inc hcu hu hx⟩


end Layout

theorem Scores.Valid.reset_low {D : Scores} {s z c Y : Nat}
    (h : Valid D s (z+1)) (hs : 0 < s) (hc : c < z) (hy : Y < c)
    (f : Score.Full (D 0) (z+1) Y c) (g : Score.Full (D 0) (z+1) c z) :
    ∃ E, SingleRound s (z+1) D (z+1) E ∧ (∀ i x y, y < z → E i x y = D i x y) ∧
      Score.Full (E 0) (z+1) Y z := by
  have pay : 0 + 1 ≤ D 0 c z := by
    rw [g.score]
    exact (h.layer hs).diag (by omega)
  have p := SingleTop.one hc (Nat.lt_succ_self z) hs pay (.inr rfl)
  refine ⟨Scores.copy D c z 0 0, ⟨_, _, _, p, by omega, rfl⟩,
    fun _ _ _ hyz => Score.copy_internal hyz, by omega, Nat.lt_succ_self z, ?_⟩
  have kept := f.copy_old (k := 0) (j := 0) (i := 0) hc
  rw [Price.old_of_lt hy, Price.old_cut hc] at kept
  exact kept.score

namespace Layout
variable {r t z : Nat} {D : Scores} {x y : Point r}
abbrev tab (r : Nat) := simulation r
theorem advance_low (h : (tab r).Mark x t z D) :
    ∃ w E e, SingleTop (r+2) (z+1) D (w+1) E e ∧ (tab r).Mark x (t+1) w E := by
  obtain ⟨alive,valid,C,H,rail⟩ := h
  have alive' := alive.mono (Nat.le_succ t)
  let a := schedule t
  by_cases ok : (stage r t).Edge a.k a.p a.c a.u
  · have pay' : ∃ w E e F, SingleTop (r+2) (z+1) D (w+1) E e ∧
        (tab r).holds ((stage r t).fire a ok) w E F ∧
        ∀ x, x < (stage r t).width → F x = e (C x) := by
      obtain ⟨C',T,J,rfl⟩ := H
      obtain ⟨w,E,e,F,U,p,R,old⟩ := J.fire_low (stage r t).valid (valid.trim (Nat.le_succ _))
        ok.2.2.1.2.2 ((stage r t).slot ok.2.2.1.2.1) ok.1 ok.2.2.2
      refine ⟨w,E,e,F ∘ ((stage r t).fire a ok).pos,p.appendLast,⟨F,U,R,rfl⟩,?_⟩
      intro i hi
      simp only [Function.comp_apply,(stage r t).pos_old a ok hi,old _ ((stage r t).slot hi)]
    obtain ⟨w,E,e,F,p,rep,old⟩ := pay'
    refine ⟨w,E,e,p,alive',p.normal.valid valid,F,?_,?_⟩
    · rw [stage_fire (show schedule t = a from rfl) ok]
      exact rep
    · rw [old _ alive]
      have g := p.normal.full rail
      have hl : e z = w := p.normal.last (Nat.zero_lt_succ z)
      rw [hl] at g
      exact g
  · refine ⟨z,D,id,.refl,alive',valid,C,?_,rail⟩
    rw [stage_succ, Stage.next, dif_neg ok]
    exact H

theorem wait_low {u : Nat} (h : (tab r).Mark x t z D) (le : t ≤ u) :
    ∃ w E e, SingleTop (r+2) (z+1) D (w+1) E e ∧ (tab r).Mark x u w E := by
  induction le with
  | refl => exact ⟨z,D,id,.refl,h⟩
  | step _ ih =>
    obtain ⟨w,E,e,p,cur⟩ := ih
    obtain ⟨v,F,f,q,nxt⟩ := advance_low cur
    exact ⟨v,F,f ∘ e,p.trans q,nxt⟩

/-- A single genuine round, even if y was born long after the witness
stage for x. The successor representation can still mention points above y. -/
theorem descend_low (h : (tab r).Mark x t z D) (lt : Source.lt y x) :
    ∃ u w F, SingleRound (r+2) (z+1) D (w+1) F ∧ (tab r).Mark y u w F := by
  obtain ⟨v,hv⟩ := y.born
  let u := max t v
  have hy : y.Alive u := Point.Alive.mono hv (Nat.le_max_right t v)
  obtain ⟨w,E,e,p,hx,vE,C,H,g⟩ := wait_low h (Nat.le_max_left t v)
  have b := lt_at hy hx lt
  obtain ⟨F,q,eq,rail⟩ := vE.reset_low (by omega) ((tab r).bound H hx) ((tab r).ordered H b) ((tab r).rail H b) g
  have vF := q.normal.valid vE
  exact ⟨u,w,F,p.before q,hy,vF,C,(tab r).frame H vF eq,rail⟩

#print axioms descend_low
end Layout
end OneY.PairPTO
