import GapBridge.FiniteCompile
import OneYTruth.OmegaPTO.Unary

/-!
# Paying exactly one physical level per band

Finite keys are charged at their own level. A full key is charged
at the following level, at a single frozen point. There is no final
full key in OpenBands. This allows the highest physical level to
serve both adjacent bands. Uses Unary.complete from the pinned
WO-PTO-Lean project.
-/
namespace OmegaY.PTO.Gap.Comp.Compact.FinitePair
open OneY.PairPTO OneY.PairPTO.Calibration OmegaY.Keys Ordinal
variable {r n i j : ℕ} {X : Type} [LinearOrder X]
variable (W : Pair r ((· < ·) : X → X → Prop)) {z : X}
abbrev Tail (z : X) := Set.Ioi z

def read (z : X) (i : ℕ) (q : WithTop (Tail z)) (a b : X) :=
  match q with
  | ⊤ => W.rel i a a b ∧ W.rel (i+1) z a b
  | (t : Tail z) => W.rel i t.val a b

@[simp] theorem finite_key (a b : X) (t : Tail z) :
    read W z i t a b ↔ W.rel i t.val a b := Iff.rfl
@[simp] theorem full_key (a b : X) :
    read W z i ⊤ a b ↔ W.rel i a a b ∧ W.rel (i+1) z a b := Iff.rfl

def layer (i : ℕ) (q : WithTop (Tail z)) : ℕ :=
  match q with
  | ⊤ => i+1
  | (_ : Tail z) => i

def root (q : WithTop (Tail z)) : X :=
  match q with
  | ⊤ => z
  | (t : Tail z) => t.val

variable {q v : WithTop (Tail z)} {a b : Tail z}
theorem payment (p : read W z i q a b) : W.rel (layer i q) (root q) a b := by
  cases q with
  | top => exact p.2
  | coe => exact p

theorem shape (p : read W z i q a b) :
    i<r ∧ (∀ t : Tail z, q=↑t → t≤a) ∧ a<b := by
  cases q with
  | top =>
    have g := W.shape p.1
    exact ⟨g.1,by simp,g.2.2⟩
  | coe t =>
    have g := W.shape ((finite_key ..).mp p)
    refine ⟨g.1,?_,g.2.2⟩
    intro v eq
    have e : t=v := WithTop.coe_injective eq
    subst v
    exact (show t.val ≤ a.val from le_of_eq_or_lt g.2.1)

theorem weaker (p : read W z i q a b) (e : v < q)
    (f : ∀ t : Tail z, v=↑t → t≤a) : read W z i v a b := by
  cases v with
  | top => exact (not_lt_of_ge le_top e).elim
  | coe t =>
    cases q with
    | top =>
      rcases (f _ rfl).eq_or_lt with rfl|l
      · exact p.1
      exact W.weaken l p.1
    | coe y =>
      have l : t<y := WithTop.coe_lt_coe.mp e
      exact W.weaken (show t.val < y.val from l) ((finite_key ..).mp p)

theorem finite_before {t : Tail z} (l : j < i ∨ (j=i ∧ (t : WithTop (Tail z))<q)) :
    j<layer i q ∨ (j=layer i q ∧ (t:Tail z).val < root q) := by
  cases q with
  | top => exact .inl (by change j < i+1;omega)
  | coe u =>
    rcases l with h|⟨rfl,h⟩
    · exact .inl h
    have l : t < u := WithTop.coe_lt_coe.mp h
    exact .inr ⟨rfl,l⟩

theorem full_before (l : j < i ∨ (j=i ∧ (⊤ : WithTop (Tail z))<q)) :
    j<layer i q ∧ (j+1<layer i q ∨ (j+1=layer i q ∧ z<root q)) := by
  have h := l.resolve_right (fun p => not_lt_of_ge le_top p.2)
  cases q with
  | top => exact ⟨Nat.lt_succ_of_lt h,.inl (Nat.succ_lt_succ h)⟩
  | coe u =>
    exact ⟨h,(Nat.eq_or_lt_of_le h).elim (fun e => .inr ⟨e,u.property⟩) Or.inl⟩

def addFirst (f : Fin n → Tail z) : Fin (n+1) → X :=
  Fin.cons (α:=fun _ => X) z (fun u => (f u).val)

theorem domain (f : Fin n → Tail z) (h : StrictMono f) : StrictMono (addFirst f) := by
  intro a b l
  cases b using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ l).elim
  | succ b =>
    cases a using Fin.cases with
    | zero => exact (f b).property
    | succ a => exact h (Fin.succ_lt_succ_iff.mp l)

theorem reflect (f : Fin n → Tail z) (c : Fin n)
    (fs : StrictMono f) (bd : ∀ a, f a < b) (p : read W z i q (f c) b) :
    ∃ g : Fin n → Tail z, StrictMono g ∧ (∀ a, g a<f c) ∧ (∀ a, a<c → g a=f a) ∧
      (∀ j (v : Template 1 n) a u, read W z j (eval v f 0) (f a) (f u) →
        read W z j (eval v g 0) (g a) (g u)) ∧
      (∀ j (v : Template 1 n) a, (j < i ∨ (j=i ∧ eval v f 0<q)) →
        read W z j (eval v f 0) (f a) b → read W z j (eval v g 0) (g a) (f c)) := by
  have below (a : Fin (n+1)) : addFirst f a < b.val := by
    cases a using Fin.cases with
    | zero => exact b.property
    | succ t => exact bd t
  obtain ⟨g,gs,gb,fix,inside,ends⟩ :=
    Unary.complete W (addFirst f) c.succ (domain f fs) below (payment W p)
  have fixed : g 0=z := fix 0 (Fin.succ_pos _)
  let l : Fin n → Tail z := fun u => ⟨g u.succ,fixed.symm.trans_lt (gs (Fin.succ_pos _))⟩
  refine ⟨l,fun _ _ a => gs (Fin.succ_lt_succ_iff.mpr a),fun a => gb a.succ,
    fun _ a => Subtype.ext (fix _ (Fin.succ_lt_succ_iff.mpr a)),?_,?_⟩
  · intro j t a u h
    cases e : t 0 with
    | none =>
      simp only [eval,Pi.toLex_apply,e,full_key] at h ⊢
      exact ⟨inside j a.succ a.succ u.succ h.1,
        fixed ▸ inside (j+1) 0 a.succ u.succ h.2⟩
    | some v =>
      simp only [eval,Pi.toLex_apply,e,finite_key] at h ⊢
      exact inside j v.succ a.succ u.succ h
  intro j t a early h
  cases e : t 0 with
  | none =>
    simp only [eval,Pi.toLex_apply,e,full_key] at h early ⊢
    obtain ⟨a1,a2⟩ := full_before early
    exact ⟨ends _ a.succ a.succ (.inl a1) h.1,
      fixed ▸ ends _ 0 a.succ a2 h.2⟩
  | some v =>
    simp only [eval,Pi.toLex_apply,e,finite_key] at h early ⊢
    exact ends j v.succ a.succ (finite_before (t:=f v) early) h

def table (lo : z<W.left) : OpenBands 1 r (Tail z) where
  R i q x y := read W z i (q 0) x.val y.val
  p := ⟨W.left,lo⟩
  E := ⟨W.right,lo.trans W.ordered⟩
  lt := W.ordered
  valid := by
    intro i q x y h
    obtain ⟨l,f,g⟩ := shape W (a:=x) (b:=y) h
    refine ⟨l,⟨fun a b _ => le_of_eq (congrArg _ (Subsingleton.elim a b)),?_⟩,g⟩
    intro j t e
    rw [Subsingleton.elim j 0] at e
    exact f t e
  initial := by
    intro i l q fit ok
    change read W z i (q 0) W.left W.right
    cases e : q 0 with
    | top =>
      have h := ok.resolve_right (fun d => by
        have a := Unary.lt_at d
        rw [e] at a
        exact not_lt_of_ge le_top a)
      exact ⟨W.initial _ l,W.weaken lo (W.initial _ h)⟩
    | coe t =>
      have u : t.val≤W.left := fit.2 _ _ e
      rw [finite_key]
      rcases u.eq_or_lt with v|v
      · rw [v];exact W.initial _ l
      exact W.weaken v (W.initial _ l)
  weaken := by
    intro i q v x y h fit e
    rcases e.eq_or_lt with rfl | u
    · exact h
    exact weaker W (a:=x) (b:=y) h (Unary.lt_at u) (fit.2 0)
  reflect := by
    intro n f c i q b h l p
    obtain ⟨g,s,bt,fix,inn,fin⟩ := reflect W (b:=b) (q:=q 0) f c h l p
    refine ⟨g,s,bt,fix,inn,?_⟩
    intro j v a e
    exact fin j v a (e.imp_right (fun u => ⟨u.1,Unary.lt_at u.2⟩))

theorem cut_bound {r m : ℕ} (pos : 0<r) (S : Aux.Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (Aux.theory S) (Aux.target Q)) [WellFoundedLT X]
    (P : Pair (r+2) ((· < ·) : X → X → Prop)) : Q.otp ≤ type ((· < ·) : X → X → Prop) := by
  obtain ⟨y,l⟩ := P.earlier (P.initial 0 (by omega))
  exact (estimate pos S Q d (table P l)).trans (type_set_le (Set.Ioi y))

theorem pair_bound {r m : ℕ} (pos : 0<r) (S : Aux.Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (Aux.theory S) (Aux.target Q)) : Q.otp ≤ kappa (r+2) := by
  let L := @Sparse.lt (r+2)
  letI := IsWellOrder.linearOrder L
  letI : WellFoundedLT (Sparse.Point (r+2)) := ⟨(sparseOrder _).wf⟩
  exact cut_bound pos S Q d (Sparse.pair _)

theorem seed_bound {r m : ℕ} (pos : 0<r) (S : Aux.Signature 0 r m) (Q : Presentation)
    (d : Aux.Refute (Aux.theory S) (Aux.target Q)) : Q.otp < seedRank (r+5) :=
  (pair_bound pos S Q d).trans_lt (kappa_bounds (r+2)).2

#print axioms table
#print axioms pair_bound
#print axioms seed_bound
end OmegaY.PTO.Gap.Comp.Compact.FinitePair
