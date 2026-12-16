/-
Some proof steps adapted from Gap/HistoryScan and BareGap/Theory in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BarePass

/-! A fixed two-parameter scan over a transitive level. A returned
triple is accepted only with an entire strict-prefix isomorphism. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


open Parse EdgeCode Levels.History
open Val (all_matrix ex_matrix imp_matrix iff_matrix alt_matrix)

theorem tripleM (p i j r : ℕ) : Matrix false (Index.triple p i j r) :=
  ex_matrix _ (.both (Pure.pair_matrix _ _ _) (Pure.pair_matrix _ _ _))

theorem rowM (g i j r : ℕ) : Matrix false (Index.row g i j r) :=
  ex_matrix _ (.both (.mem _ _) (tripleM _ _ _ _))

theorem addressM (i j : ℕ) : Matrix false (address i j) :=
  .both (.mem _ _) (alt_matrix (.mem _ _) (.both (.eq _ _) (.mem _ _)))

theorem prefixM : Matrix false initialChart :=
  .both (Val.all_matrix _ (imp_matrix (.mem _ _) (Val.all_matrix _
      (imp_matrix (.mem _ _) (.mem _ _)))) |>.both
    (Val.all_matrix _ (imp_matrix (.mem _ _) (Val.all_matrix _
      (imp_matrix (.mem _ _) (Val.all_matrix _ (imp_matrix (.mem _ _) (.mem _ _))))))))
  (ex_matrix _ (.both
    (all_matrix _ (imp_matrix (.mem _ _) (ex_matrix _ (ex_matrix _ (ex_matrix _
      (.both (addressM _ _) (.both (.mem _ _) (tripleM _ _ _ _))))))))
    (.both (all_matrix _ (all_matrix _ (imp_matrix (addressM _ _) (ex_matrix _
      (rowM _ _ _ _)))))
      (.both (all_matrix _ (imp_matrix (.mem _ _) (ex_matrix _ (ex_matrix _ (rowM _ _ _ _)))))
        (all_matrix _ (all_matrix _ (all_matrix _ (imp_matrix (rowM _ _ _ _)
          (all_matrix _ (all_matrix _ (all_matrix _ (imp_matrix (rowM _ _ _ _)
          (.both (iff_matrix (.eq _ _) (.both (.eq _ _) (.eq _ _)))
            (iff_matrix (.mem _ _) (alt_matrix (.mem _ _) (.both (.eq _ _) (.mem _ _)))))))))))))))))

/-- Variable 0 is a candidate triple, 8 the head height, 9 the stopping ordinal. -/
def scanRows : Formula :=
  .ex 17 (.and (.eq 17 8) (.ex 23 (.ex 29 (.ex 11
    (.and (bel 23 17) (.and (bel 29 17) (.and (bel 11 9)
      (.and (Index.triple 0 23 29 11) (.ex 0 (.and (.eq 0 11) initialChart))))))))))

theorem scanM : Matrix false scanRows :=
  ex_matrix _ (.both (.eq _ _) (ex_matrix _ (ex_matrix _ (ex_matrix _
    (.both (.mem _ _) (.both (.mem _ _) (.both (.mem _ _)
      (.both (tripleM _ _ _ _) (ex_matrix _ (.both (.eq _ _) prefixM))))))))))

theorem scanR (σ : ℕ → U) :
    Sat V scanRows σ ↔ ∃ i j r, Mem V i (σ 8) ∧ Mem V j (σ 8) ∧ Mem V r (σ 9) ∧
      Index.Triple V (σ 0) i j r ∧ Prefix V (σ 8) i j r := by
  simp (disch := decide) only [Sat,scanRows,Real,bel,Mem,Index.triple_real,chart_real,
    update_self,update_of_ne]
  simp

def Present (V : ℕ → U → U → Prop) (p a i j r : U) :=
  ∃ g, Mem V g p ∧ ChartAt V a i j r g

theorem local_iff (H : HeadData V) (tr : Head.Trans V p) (hw : Mem V H.omega p)
    (a i j r : Inside V p) :
    Prefix (inner V p) a i j r ↔ Present V p a.val i.val j.val r.val := by
  let E := Inside.passage H tr hw
  rw [asPrefix]
  exact ⟨fun ⟨g,h⟩ => ⟨g.val,g.property,(Passing.code E a i j r g).mp h⟩,
    fun ⟨g,m,h⟩ => ⟨⟨g,m⟩,(Passing.code E a i j r ⟨g,m⟩).mpr h⟩⟩

theorem draw (H : HeadData V) (s : Step V p b) (hw : Mem V H.omega p)
    (ha : Mem V a p) (ht : Mem V t p) (cl : Closed V p) :
    ∃ g, Mem V g b ∧ ∀ x, Mem V x g ↔
      ∃ i j r, Mem V i a ∧ Mem V j a ∧ Mem V r t ∧
        Index.Triple V x i j r ∧ Present V p a i j r := by
  let A : Inside V p := ⟨a,ha⟩
  let T : Inside V p := ⟨t,ht⟩
  let E := Inside.passage H s.tr hw
  obtain ⟨g,l,e⟩ := s.two A T scanM
  refine ⟨g,l,fun x => (e x).trans ?_⟩
  simp (disch := decide) only [scanR,Truth.twoEnv,Truth.singletonEnv,update_self,update_of_ne]
  constructor
  · rintro ⟨x,rfl,i,j,r,h,k,v,w,d⟩
    exact ⟨i.val,j.val,r.val,h,k,v,(Passing.triple E x i j r).mp w,
      (local_iff H s.tr hw A i j r).mp d⟩
  rintro ⟨i,j,r,h,k,v,⟨q,f,bx⟩,d⟩
  have hi := s.tr _ ha _ h
  have hj := s.tr _ ha _ k
  have hr := s.tr _ ht _ v
  obtain ⟨q',mq,qf⟩ := cl.pair _ _ hi hj
  obtain rfl := Val.Bounded.pair_unique H qf f
  obtain ⟨x',mx,xf⟩ := cl.pair _ _ mq hr
  obtain rfl := Val.Bounded.pair_unique H xf bx
  exact ⟨⟨_,mx⟩,rfl,⟨_,hi⟩,⟨_,hj⟩,⟨_,hr⟩,h,k,v,
    (Passing.triple E ⟨_,mx⟩ ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,hr⟩).mpr ⟨_,qf,xf⟩,
    (local_iff H s.tr hw A ⟨_,hi⟩ ⟨_,hj⟩ ⟨_,hr⟩).mpr d⟩

#print axioms draw
end OmegaY.PTO.Gap.Thin.Bare.Reglue
