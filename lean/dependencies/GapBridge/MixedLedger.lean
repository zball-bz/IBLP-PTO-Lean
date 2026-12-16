import GapBridge.OneSlotLayout

/-!
# A finite initial segment of root prices on the service band

The logical array has r moving layers and one layer on which only the
first H (fixed) roots may be used. The physical top layer can also perform
service payments. Pointwise domination after truncation, including the
diagonal, makes this a simultaneous invariant under all allowed payments.

The replay construction uses OneY/PairPTO/{Simulation,Realized,Layout}.lean
in Phyrion1343/WO-PTO-Lean e198ad45ffc3c8cc697eee354471cd58da20998b,
Apache-2.0. The truncated invariant and the top payments are new.
-/
namespace OneY.PairPTO.Mixed
open Components Scores Migration

variable {r n z w H c u k θ j : Nat} {M T : Prices} {D E : Scores}
  {C e : Nat → Nat} {A : Activity}

def Ledger (r H n : Nat) (M : Prices) (D : Scores) (C : Nat → Nat) : Prop :=
  ∀ {x y}, x ≤ y → y < n → min H (M r x y) ≤ D (r+1) (C x) (C y)

theorem Ledger.initial (r H n : Nat) :
    Ledger r H n Prices.full Scores.initial (fun x => 3*x) := by
  intro x y _ _
  simp only [Prices.full, Scores.initial]
  omega

theorem Ledger.frame (J : Ledger r H n M D C) (L : Layout r n z M D C T A)
    (eq : ∀ i x y, y < z → E i x y = D i x y) : Ledger r H n M E C := by
  intro x y hxy hy
  rw [eq _ _ _ (L.semantic hy).bound]
  exact J hxy hy

theorem Ledger.prepare (J : Ledger r H n M D C) (L : Layout r n z M D C T A)
    (p : Prepare (r+2) z D w E e) : Ledger r H n M E (e ∘ C) := by
  intro x y hxy hy
  exact Nat.le_trans (J hxy hy) (p.ge (mono_C L.inc hxy hy))

theorem locked (lock : H ≤ c) (u v : Nat) :
    min H (Price.liftPrice c u v) = min H v := by
  unfold Price.liftPrice
  split <;> omega

/-- A single update of either kind. On a lower payment the two crossing
prices are zero. On a top payment they are truncated by the very same row. -/
theorem Ledger.main (J : Ledger r H n M D C) (L : Layout r n z M D C T A)
    (src : M.Valid (r+1) n) (hcu : c < u) (hu : u < n) (lock : H ≤ c)
    (hk : k ≤ r) (direct : k = r → j = θ) :
    Ledger r H (n+(u-c)) (Prices.copy M c u k θ)
      (Scores.copy D (C c) (C u) (k+1) j) (roles C c u) := by
  intro x y hxy hyn
  have cu := L.inc hcu hu
  unfold Prices.copy Scores.copy
  by_cases hy : y < u
  · rw [roles_input hy, roles_input (by omega : x < u),
        Price.copy_internal hy, Score.copy_internal (L.inc hy hu)]
    exact J hxy (by omega)
  have uy : u ≤ y := by omega
  have yo := origin_bound hu hyn
  have cy := origin_le uy hcu
  rw [roles_suffix uy]
  by_cases hx : x < c ∨ u ≤ x
  · have line : origin c u x ≤ origin c u y := by
      rcases hx with a | b
      · rw [origin_input (by omega : x < u)]
        omega
      · rw [origin_suffix b, origin_suffix uy]
        omega
    have ro : roles C c u x = Price.old (C c) (C u) (C (origin c u x)) := by
      rcases hx with a | b
      · rw [roles_input (by omega : x < u), origin_input (by omega : x < u),
          Price.old_of_lt (L.inc a (by omega))]
      · exact roles_suffix b
    have xo : Price.old c u (origin c u x) = x := by
      rcases hx with a | b
      · rw [origin_input (by omega : x < u), Price.old_of_lt a]
      · exact old_origin hcu b
    have val := (src.layer (Nat.lt_succ_self r)).copy_old
      (cap := Prices.cap k θ u r) hcu line yo
    rw [xo,old_origin hcu uy] at val
    rw [ro,val,locked lock,Score.copy_old cu (mono_C L.inc line yo),
        Score.updated_above (by omega : k+1 ≤ r+1)]
    exact J line yo
  have xc : c ≤ x := by omega
  have xu : x < u := by omega
  rw [Step.crossing xc xu uy, roles_input xu,
    Score.copy_cross cu (mono_C L.inc xc (by omega)) (L.inc xu hu)
      (mono_C L.inc cy yo), Score.seam, Score.updated_above (by omega : k+1 ≤ r+1)]
  have a := J (Nat.le_of_lt xu) hu
  have b := J cy yo
  have d := locked lock u (M r c (origin c u y))
  by_cases eq : k = r
  · subst k
    rw [direct rfl]
    simp only [Prices.cap,Score.cap,Nat.lt_irrefl,↓reduceIte]
    omega
  · simp only [Prices.cap,if_neg (show ¬ r < k by omega),if_neg (show ¬ r = k by omega),
      Nat.zero_min,Nat.min_zero,Nat.zero_le]

theorem trim (src : M.Valid (r+1) n) : M.Valid r n :=
  ⟨fun hi => src.layer (by omega), fun h hj => src.lower h (by omega)⟩

theorem lowers (L : Layout r n z M D C T A) (src : M.Valid (r+1) n)
    (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n) (pay : θ+1 ≤ M r c u)
    {i} (hi : i < r) :
    ReplayLayer n z (M i) (D (i+1)) C (T i) (A i) c u (Prices.cap r θ u i)
      (r+1) θ (i+1) := by
  have cap : Prices.cap r θ u i = u := if_pos hi
  refine ⟨from_payment src hcu hu (Nat.lt_succ_self r) pay (by omega),
      v.layer (by omega),L.layer hi,?_,fun _ => cap,?_,?_⟩
  · intro p ep hp
    omega
  · intro eq
    omega
  · intro gt
    omega

theorem pay_top (J : Ledger r H n M D C) (L : Layout r n z M D C T A)
    (src : M.Valid (r+1) n) (v : D.Valid (r+2) z)
    (hcu : c < u) (hu : u < n) (ht : θ < H) (pay : θ+1 ≤ M r c u) :
    let F := Prices.copy M c u r θ
    let G := Scores.copy D (C c) (C u) (r+1) θ
    Prepare (r+2) z D (z+(C u-C c)) G (Price.old (C c) (C u)) ∧
      Layout r (n+(u-c)) (z+(C u-C c)) F G (roles C c u)
        (fun i => heads C (T i) c u) (live (n+(u-c)) F) := by
  have paid : θ+1 ≤ D (r+1) (C c) (C u) := by
    have := J (Nat.le_of_lt hcu) hu
    omega
  have U := L.semantic hu
  have prep := Prepare.one (L.inc hcu hu) U.bound (Nat.lt_succ_self (r+1)) paid
  refine ⟨prep,fun a b => roles_inc hcu hu L.inc a b,?_,?_,?_⟩
  · intro p hp
    exact (L.semantic (origin_bound hu hp)).copy v (by omega) L.inc hcu hu
      (by omega) (by omega) paid U (view_roles hcu hu L.inc hp)
  · intro i hi
    exact (lowers L src v hcu hu pay hi).realized
  · intro i p x hi tx
    have B := lowers L src v hcu hu pay hi
    have old := B.src.ticket B.rep.registry B.ready tx
    exact (L.service hi old).copy v (by omega) L.inc hcu hu
      (by omega) (by omega) paid U (B.src.view B.rep.toPlacement B.ready tx)

theorem fire (J : Ledger r H n M D C) (L : Layout r n z M D C T (live n M))
    (src : M.Valid (r+1) n) (v : D.Valid (r+2) z) (hcu : c < u) (hu : u < n)
    (lock : H ≤ c) (hk : k < r+1) (guard : k < r ∨ θ < H) (pay : θ+1 ≤ M k c u) :
    let F := Prices.copy M c u k θ
    ∃ w E e C' T', Prepare (r+2) z D w E e ∧
      Layout r (n+(u-c)) w F E C' T' (live (n+(u-c)) F) ∧
      Ledger r H (n+(u-c)) F E C' ∧
      ∀ x, x < n → C' (Price.old c u x) = e (C x) := by
  by_cases lt : k < r
  · obtain ⟨w,E,e,V,B,p,K,ready⟩ := L.prepare (trim src) v hcu hu lt pay
    obtain ⟨q,R⟩ := K.main (trim src) (p.valid v) hcu hu lt pay ready
    exact ⟨_,_,_,_,_,p.trans q,R,Ledger.main (J.prepare L p) K src hcu hu lock
      (Nat.le_of_lt lt) (by intro h; omega),fun _ hx => Layout.roles_old K.inc hcu hu hx⟩
  · have eq : k = r := by omega
    subst k
    obtain ⟨p,R⟩ := pay_top J L src v hcu hu (by omega) pay
    exact ⟨_,_,_,_,_,p,R,J.main L src hcu hu lock (Nat.le_refl r) (fun _ => rfl),
      fun _ hx => Layout.roles_old L.inc hcu hu hx⟩

#print axioms fire
end OneY.PairPTO.Mixed
