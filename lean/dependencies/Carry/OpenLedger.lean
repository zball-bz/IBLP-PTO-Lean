/-
Proofs adapted from BareGap/Charged, BareGap/Answers and BareGap/Read in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes in this file:
The numerical reference alphabet sits strictly below a. We use no full-height answer beyond the one moving price.
-/
import Carry.OpenPermit

namespace OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {d r k : ℕ} {H : HeadData V} {A : Raw (Tests V)}

open Enumeration
open OneY.PairPTO.ACA.Geo.Mixed (Ledger Response Inc Cheap Start)
variable {g : Old V} {K : ℕ}
theorem Enough.answer (w : Enough H A K) {u : Prices H (K+2)} {x b : Axis H}
    (bound : b < a H) (e : w.rel u x b) :
    letI := numOrder H
    ∀ (n : Num V) (f : Tuple n (Axis H)), TupleCode.Coded H n f → StrictMono f → Low f b →
      Answer (DiagramCode.language H A 1 (K+2)) w.rel (table w.rel b u f) f x := by
  letI := numOrder H
  intro n f t m l
  obtain ⟨_,xb,fit,req⟩ := (w.rows b u (.inl bound) x).mp e
  have v : ∀ i, ValidDigit H ((ofLex u).2 i) :=
    fun i y a => (fit.2 i y a).trans_lt (xb.trans_le (le_height H _))
  exact req n _ (w.coded b u v n f t) f ⟨t,m,l,fun _ _ _ _ e => e,
    fun _ _ _ e => e.2⟩ (fun _ _ _ e => e.1)

namespace Enough
variable {W : Enough H A K}

variable (W) (e : Num V ≃ Set.Iic W.E)
def L (x y : Num V) := (e x).val < (e y).val
def atom (i : Fin (K+2)) (p x y : Num V) :=
  W.rel (charge (K+1) i (e p).val) (e x).val (e y).val

theorem lower {i : Fin (K+2)} {p q x y : Num V}
    (h : i.val < (K+1) → p = q ∨ W.L e p q) (t : W.atom e i q x y) : W.atom e i p x y := by
  by_cases l : i.val < (K+1)
  · rcases h l with rfl|lt
    · exact t
    have b := (W.rows.shape ((e y).property.trans_lt W.hi) t).2.2
    simp only [charge,if_pos l] at b
    exact W.rows.weaken ((e y).property.trans_lt W.hi) t (charge_lower (.inr ⟨rfl,l,lt⟩)).le (charge_ok _ _ _)
      (charge_fit fun _ => lt.le.trans (b.2 0 _ rfl))
  simp only [atom,charge,if_neg l] at t ⊢
  exact t

theorem def_atom (list : Lists H g.val e) (i : Fin (K+2)) {p x y : X → Num V}
    (hp : Calc H Γ p) (hx : Calc H Γ x) (hy : Calc H Γ y) :
    Def V Γ (fun w => W.atom e i (p w) (x w) (y w)) := by
  have q := GOneRead.point W.hi list hp
  have a := GOneRead.point W.hi list hx
  have b := GOneRead.point W.hi list hy
  have bd (z : Num V) := (e z).property.trans_lt W.hi
  unfold atom charge
  split_ifs
  · exact W.read _ (Map.refl Γ) i
      ⟨fun w _ z l => (WithTop.coe_injective l) ▸ bd (p w),fun _ => q⟩ a b (fun _ => bd _)
  exact W.read _ (Map.refl Γ) i
    ⟨fun _ _ _ l => (WithTop.coe_ne_top l.symm).elim,fun _ => Eval.constAxis _⟩ a b
    (fun _ => bd _)

theorem induct (list : Lists H g.val e) : Induct (Reals V) (W.L e) := by
  rintro Y ⟨u,_,rfl⟩ step i
  by_contra no
  let fail := fun z : U => ∃ j : Num V, Graph.Entry V g.val j.val z ∧ ¬Mem V j.val u
  have d : Def V {id} fail := by
    refine Def.existsNum H ?_
    intro X Γ π m j a
    exact (Def.entry (Term.const _) a (m.term (show Term {id} (id : U → U) from .inl rfl))).and
      (Def.mem a (Term.const _)).neg
  obtain ⟨p,b,env,ctx,sem⟩ := d
  obtain ⟨q,l,f,σ,w,m⟩ := Def.unary (V := V) b env ctx H.height
  obtain ⟨s,law⟩ := Canonical.separate H _ l f σ
  rw [w] at law
  have iff (z : U) : Mem V z s ↔ Mem V z H.height ∧ fail z :=
    (law z).trans (and_congr Iff.rfl ((m z).trans (sem z)))
  have bd (x) := (e x).property.trans_lt W.hi
  have have_bad (j) (h : ¬Reduct.read V u j) : Mem V (e j).val.val s :=
    (iff _).mpr ⟨bd j,j,(list j _ (bd j)).mpr rfl,h⟩
  obtain ⟨z,hz,min⟩ := regular H s ⟨_,have_bad i no⟩
  obtain ⟨a,j,b,n⟩ := (iff _).mp hz
  obtain ⟨v,d,rfl⟩ := ((chart H).old _).mp a
  have eq := (list _ _ d).mp b
  apply n
  apply step j
  intro k less
  by_contra h
  have t := (show (e k).val < (e j).val from less).trans_eq eq
  exact min _ t (have_bad k h)


variable (W : Enough H A K) (C : Arithmetic H A) (e : Num V ≃ Set.Iic W.E)

theorem reflect (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    ∀ ⦃k b c u v⦄, b ≤ c → c < u → Inc C.model (W.L e) (A.S u) v →
      W.atom e k (Digit A v b) (Digit A v c) (Digit A v u) →
        ∃ w, Response C.model (K+1) (W.L e) (W.atom e) k b c u v w := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  intro k b c u v bc cu o ctrl
  let a := GOneRead.labels A e v
  let f : Tuple u (Axis H) := fun i => a i.val
  have inc {i j : Num V} (l : i < j) (m : j ≤ u) : a i < a j :=
    o l ((C.nums.lt_succ _ _).mpr m)
  have mono : StrictMono f := fun i j l => inc l j.property.le
  have low : Low f (a u) := fun i => inc i.property le_rfl
  have code : TupleCode.Coded H u f := TupleCode.tuple C.digits W.hi list u v
  obtain ⟨z,h,pin⟩ := W.answer ((e _).property.trans_lt W.hi) ctrl u f code mono low
  have bd : Low z W.E := fun i => (h.low i).trans_le (e _).property
  obtain ⟨w,l⟩ := TupleCode.encode C.digits C.names.frame C.nums W.hi list _ z h.code bd
  let t := GOneRead.labels A e w
  have eq (i) (d : i < u) : t i = z ⟨i,d⟩ := l ⟨i,d⟩
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro i j ij ju
    change t i < t j
    rw [eq i (ij.trans ju),eq j ju]
    exact h.mono ij
  · intro i iu
    change t i < a c
    rw [eq i iu]
    exact h.low _
  · intro i ic
    apply GOneRead.labels_inj (e := e)
    exact (eq i (ic.trans cu)).trans (pin _ (inc ic cu.le))
  · intro i p x y px xy yu edge
    let Y : Ix u := ⟨y,yu⟩
    let X : Ix u := ⟨x,xy.trans yu⟩
    let P : Ix u := ⟨p,px.trans_lt X.property⟩
    have a₀ : W.rel (InternalHull.Price i (value (slot (K+1) i P) f)) (f X) (f Y) := by
      rw [charge_slot]
      exact edge
    have b₀ := h.inner i (slot (K+1) i P) X Y a₀
    rw [charge_slot] at b₀
    change W.rel (charge (K+1) i (t p)) (t x) (t y)
    rw [eq p P.property,eq x X.property,eq y Y.property]
    exact b₀
  intro i p x px xu cheap edge
  let X : Ix u := ⟨x,xu⟩
  let P : Ix u := ⟨p,px.trans_lt xu⟩
  have ce : Cheap (K+1) i (f P) k (a b) := by
    rcases cheap with l|⟨rfl,t,l⟩
    · exact .inl l
    exact .inr ⟨rfl,t,inc l (bc.trans cu.le)⟩
  have endEdge : InternalHull.Price i (value (slot (K+1) i P) f) < charge (K+1) k (a b) ∧
      W.rel (InternalHull.Price i (value (slot (K+1) i P) f)) (f X) (a u) := by
    rw [charge_slot]
    exact ⟨charge_lower ce,edge⟩
  have reply := h.ends i (slot (K+1) i P) X endEdge
  rw [charge_slot] at reply
  change W.rel (charge (K+1) i (t p)) (t x) (a c)
  rw [eq p P.property,eq x X.property]
  exact reply

noncomputable def ledger (list : Lists H g.val e) :
    letI := numOrder H
    letI : Zero (Num V) := ⟨A.zero⟩
    Ledger C.model (K+1) (K+2) := by
  letI := numOrder H
  letI : Zero (Num V) := ⟨A.zero⟩
  exact {
    L := W.L e
    R := W.atom e
    ord_def := fun p q => Eval.axis_lt (GOneRead.point W.hi list p) (GOneRead.point W.hi list q)
    edge_def := fun i _ _ _ p q t => W.def_atom e list i p q t
    trans := fun _ _ _ l m => lt_trans l m
    ti := fun _ h => W.induct e list _ (Def.reals h H)
    weaken := fun _ _ _ _ _ l m => W.lower e l m
    chain := fun _ _ _ _ _ h l => W.rows.trans ((e _).property.trans_lt W.hi) ((e _).property.trans_lt W.hi) h l
    reply := W.reflect C e list
  }

end Enough
#print axioms Enough.ledger
end OmegaY.PTO.Gap.Thin.Bare.Endpoint.OpenBand
