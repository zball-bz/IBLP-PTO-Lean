/-
Some proof steps adapted from Gap/RowReflect in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareOpen
import OneYTruth.Gap.NameIso

/-! A fixed formula may use any finite number of parameters from
the earlier level. Use an actual internal assignment, with no
assumption of standardness on the internal numbers. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Parse Truth

theorem fit_parameters (H : HeadData V) (r : RowTest V a d t)
    (σ : ℕ → Inside V a) (n : ℕ) :
    ∃ v k, ∃ f : ℕ → U, Mem V v d ∧ Graph.OnDomain V v k ∧ FiniteOrd V k ∧
      ∀ j<n, Mem V (f j) k ∧ Graph.Entry V v (f j) (σ j).val := by
  induction n with
  | zero =>
    obtain ⟨v,k,h,e,m⟩ := start r
    exact ⟨v,k,fun _ => k,h,e,m,fun j l => (Nat.not_lt_zero j l).elim⟩
  | succ n ih =>
    obtain ⟨v,k,f,h,e,m,all⟩ := ih
    obtain ⟨w,l,b,_,s,u,y,z,lift⟩ := r.1.push H h e (σ n).property
    refine ⟨w,l,update f n k,b,s,u,?_⟩
    intro j q
    rcases Nat.lt_succ_iff_lt_or_eq.mp q with h|rfl
    · rw [update_of_ne h.ne]
      exact ⟨(y _).mpr (.inl (all _ h).1),lift _ _ (all _ h).2⟩
    rw [update_self]
    exact ⟨(y _).mpr (.inr rfl),z⟩

theorem define_all (H : HeadData V) (r : RowTest V a d t)
    (next : Levels.Def V (tests V) b a d t) {φ : Formula} (m : Matrix false φ)
    (σ : ℕ → Inside V a) :
    ∃ g, Mem V g b ∧ ∀ z, Mem V z g ↔
      ∃ x : Inside V a, x.val=z ∧ EdgeCode.Sat (inner V a) φ (update σ 0 x) := by
  let n := width φ
  obtain ⟨v,k,f,mv,onv,u,ok⟩ := fit_parameters H r σ n
  obtain ⟨s,c,h⟩ := finite_succ H u
  let good (i : ℕ) := i≠0 ∧ i<n
  let π (i : ℕ) := if good i then f i else k
  have mt (i) : Mem V (π i) s := by
    apply (c _).mpr
    unfold π
    split
    · next a => exact .inl (ok _ a.2).1
    exact .inr rfl
  obtain ⟨q,l,fq⟩ := represent H r m s h π mt
  obtain ⟨g,p,e⟩ := next.2 _ _ ⟨mv,k,s,onv,c,l⟩
  let env (x : Inside V a) (i : ℕ) := if good i then σ i else x
  have fits (x : Inside V a) {w : U} (j : Val.Append V v x.val w) :
      Match V a w π (env x) := by
    intro i
    apply (j.entry H onv).mpr
    unfold π env
    split
    · next a => exact .inl (ok _ a.2).2
    exact .inr ⟨rfl,rfl⟩
  have agree (x : Inside V a) : EdgeCode.Sat (inner V a) φ (env x) ↔
      EdgeCode.Sat (inner V a) φ (update σ 0 x) := by
    apply (Ren.identity φ).transfer _ (fun _ _ => rfl)
    intro i hi
    by_cases b : i=0
    · subst i; simp [env,good]
    have v : good i := ⟨b,BoundedDef.free_lt hi⟩
    simp [env,v,b]
  refine ⟨g,p,fun z => ?_⟩
  rw [e z]
  constructor
  · rintro ⟨b,w,mw,ap,truth⟩
    let x : Inside V a := ⟨z,b⟩
    exact ⟨x,rfl,(agree x).mp ((fq _ mw (push_length H r mw onv c ap) _ (fits x ap)).mp truth)⟩
  rintro ⟨x,rfl,f⟩
  obtain ⟨w,mw,j⟩ := r.1.2.2 _ mv _ x.property
  exact ⟨x.property,w,mw,j,(fq _ mw (push_length H r mw onv c j) _ (fits x j)).mpr
    ((agree x).mpr f)⟩

#print axioms define_all
end OmegaY.PTO.Gap.Thin.Bare.Reglue
