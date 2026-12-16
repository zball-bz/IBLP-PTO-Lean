import Carry.BareLast
import OneYTruth.Gap.GOne

/-!
In the common language of the pinned repository, a smaller exhausted
dimension even forbids the power certificate of the next dimension.
This is a statement about potentially nonstandard first-order structures.
It does not appeal to the external well-foundedness of their ordinals.
-/
namespace GapStudy
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Thin.Bare
open OmegaY.PTO.Gap.Thin.Bare.Reglue OmegaY.PTO.Gap.Thin.PacketTower
open OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.PTO.Gap.Reduct
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {i j k : ℕ} {b c x y : U} {ex : Bool}

theorem power_below (H : HeadData V) (p : Index.Power V k H.height b)
    (q : Index.Power V k H.height c) : Below V b c := by
  induction k generalizing b c with
  | zero =>
    rw [Index.Power] at p q
    rw [one_eq H p.2 q.2]
    exact fun _ t => t
  | succ k ih =>
    obtain ⟨_,p,u⟩ := p
    obtain ⟨_,q,v⟩ := q
    exact PacketTower.monotone H u v (ih p q) (fun _ t => t)

theorem power_positive (H : HeadData V) (p : Index.Power V k H.height b) :
    ∃ x, Mem V x b := by
  obtain ⟨z,m,e⟩ := PacketTower.zero H
  induction k generalizing b with
  | zero =>
    rw [Index.Power] at p
    exact ⟨z,zero_in_one H e p.2⟩
  | succ k ih =>
    obtain ⟨_,p,u⟩ := p
    obtain ⟨_,t⟩ := ih p
    exact ⟨z,prod_right H u t _ (H.height_ord.1 _ (omega_below H) _ m)⟩

theorem lower_power (l : i ≤ j) (p : Index.Power V j x y) :
    ∃ z, Index.Power V i x z := by
  induction l generalizing y with
  | refl => exact ⟨_,p⟩
  | step _ h =>
    obtain ⟨_,q,_⟩ := p
    exact h q

theorem finite_cut {N : Num V} (H : HeadData V)
    (cut : Check.Cut V k N.val H.height b c) (p : Index.Power V (k+1) H.height y) :
    Mem V c y := by
  obtain ⟨u,h,l,m,r,e,f,t,s,w⟩ := cut
  have mω := finite_op H t (numeral H e) ((H.numbers _).mp N.property)
  have rω := finite_op H s mω (numeral H f)
  obtain ⟨_,q,v⟩ := p
  obtain ⟨_,pos⟩ := power_positive H q
  exact mul_lt H w v (power_below H u q) pos (H.height_ord.1 _ (omega_below H) _ rω)

/-- In an exhausted model of dimension k there is no set-sized
certificate for a^(k+1), even if the numbers are nonstandard. -/
theorem excludes_next (M : Universe Truth.checks k true V)
    (p : Index.Power V (k+1) M.height x) : False := by
  let H := M.toHeadData
  obtain ⟨_,_,u⟩ := (show ∃ y, Index.Power V k M.height y ∧ Index.Times V y M.height x from p)
  have ox := u.2.2.1
  obtain ⟨N,d,f,b,c,s,v,t,l,g,z,r,⟨a,A,h,w,ha,hA,m⟩,cover⟩ := M.cover rfl x
  rw [(M.nameHeight _).mp ha,(M.nameA _).mp hA] at m
  rw [Truth.local_exact] at r
  obtain ⟨D,e⟩ := makeBook H r ⟨h,w,m⟩
  have below := finite_cut (N:=N) H l.2.2.1 p
  have member : Mem V x (D.L c) := by rw [←D.end_eq,e];exact cover rfl
  have above := (D.trace c (.inr rfl) D.atHead x).mpr ⟨member,ox⟩
  exact irreflexive H _ (ox.1 _ below _ above)

theorem provides_power (M : Universe Truth.checks k ex V) :
    ∃ b, Index.Power V k M.height b := by
  obtain ⟨w,m,_⟩ := PacketTower.zero M.toHeadData
  obtain ⟨_,_,b,_,_,_,_,_,_,l,_⟩ := M.read ⟨w,(M.numbers w).mpr m⟩
  exact ⟨b,l.2.2.1.1⟩

/-- An exhaustion in the lower dimension is incompatible even
with the version of the higher theory that omits its own exhaustion. -/
theorem incompatible (l : i < j) (M : Universe Truth.checks i true V)
    (L : Universe Truth.checks j ex V) : False := by
  obtain ⟨b,p⟩ := provides_power L
  rw [(M.nameHeight _).mp ((L.nameHeight _).mpr rfl)] at p
  obtain ⟨_,q⟩ := lower_power l p
  exact excludes_next M q

theorem inconsistent_pair (l : i < j) (ex : Bool) (φ : Formula) :
    Derives (Readback.thin ∅) (theory true i ∪ theory ex j) φ := by
  apply OneY.PairPTO.ACA.Second.complete
  intro X _ W D ne _ h
  obtain ⟨M⟩ := (model_iff (V:=W) (exhaust:=true) (i:=i)).mp fun p a =>
    (Defined.pure_valid ne (Sentences.first a)).mp (h p (.inl a))
  obtain ⟨L⟩ := (model_iff (V:=W) (exhaust:=ex) (i:=j)).mp fun p a =>
    (Defined.pure_valid ne (Sentences.first a)).mp (h p (.inr a))
  exact (incompatible (Nat.succ_lt_succ l) M L).elim

theorem inconsistent_union (φ : Formula) :
    Derives (Readback.thin ∅) (⋃ i : ℕ, theory true i) φ :=
  (inconsistent_pair (show 0 < 1 by decide) true φ).mono
    (Set.union_subset (Set.subset_iUnion _ 0) (Set.subset_iUnion _ 1))

theorem all_orders (Q : Declared.Order) : proves (⋃ i : ℕ, theory true i) Q :=
  inconsistent_union (Original.wo Q)

#print axioms excludes_next
#print axioms provides_power
#print axioms incompatible
#print axioms inconsistent_pair
#print axioms inconsistent_union
#print axioms all_orders
end GapStudy
