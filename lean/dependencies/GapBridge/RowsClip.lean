import GapBridge.RowsBase
import OneYTruth.Gap.RowRecRows

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneClip.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}

abbrev Table (H : HeadData V) (k : ℕ) := State H (k+2) 1
abbrev Prices (H : HeadData V) (k : ℕ) := Profile (k+2) 1 (Axis H)
abbrev Edges (H : HeadData V) (k : ℕ) := InternalHull.Rel (k+2) 1 (Axis H)

def clip (n : Num V) (W : Table H k) : Table H k := fun s x => Good n s ∧ W s x

def Check (n : Num V) (A : Raw (Tests V)) (W : Table H k) (t : Idx H k) :=
  ∀ s, Good n s → s ≤ t → ∀ x, W s x ↔ clause A (clip n W) s x

def Allowed (n : Num V) (p : Prices H k) := place H ((ofLex p).2 0) ≤ number H n

def Restricted (H : HeadData V) (n : Num V) (A : Raw (Tests V)) (R : Edges H k) :=
  letI := numOrder H
  ∀ b, b ≤ a H → ∀ p x, R p x b ↔
    Allowed n p ∧ x < b ∧ PTO.Fits (ofLex p).2 x ∧
      InternalHull.Request (DiagramCode.language H A (k+2) 1) R p x b

variable {W Z₀ : Table H k} {s t : Idx H k} {x : Axis H}

theorem Check.restrict (p : Check n A W t) (l : s ≤ t) : Check n A W s :=
  fun _ g h => p _ g (h.trans l)

theorem clip_agree (p : ∀ t, Good n t → t < s → ∀ y, W t y ↔ Z₀ t y) :
    Agree (clip n W) (clip n Z₀) s := by
  intro t l y
  exact ⟨fun h => ⟨h.1,(p t h.1 l y).mp h.2⟩,fun h => ⟨h.1,(p t h.1 l y).mpr h.2⟩⟩

theorem digit_low (l : x < s.target) (fit : PTO.Fits (key s) x) :
    s.digits 1 < s.target ∨ s.digits 1 = a H := by
  by_cases e : s.digits 1 = a H
  · exact .inr e
  have eq : key s 1 = ↑(s.digits 1) := if_neg e
  exact .inl ((fit.2 1 _ eq).trans_lt l)

theorem realize (p : ∀ t, Check n A W t) :
    ∃ R : Edges H k, Restricted H n A R ∧
      ∀ (j : Fin 1) (q : Key (k+2) (Axis H)) x y, (∀ i, ValidDigit H (q i)) →
        (R (InternalHull.Price j q) x y ↔ clip n W (encode y j q) x) := by
  letI := numOrder H
  let R : Edges H k := fun u x b =>
    (∀ i, ValidDigit H ((ofLex u).2 i)) ∧ lookup (clip n W) u x b
  have atom (j : Fin 1) (q : Key (k+2) (Axis H)) (v : ∀ i, ValidDigit H (q i))
      (x y : Axis H) :
      R (InternalHull.Price j q) x y ↔ lookup (clip n W) (InternalHull.Price j q) x y :=
    and_iff_right v
  have h (m : Num V) (d : InternalHull.Diagram (k+2) 1 m) (f : Tuple m (Axis H)) (b : Axis H) :
      Holds (DiagramCode.language H A (k+2) 1) R d f b ↔
      Holds (DiagramCode.language H A (k+2) 1) (lookup (clip n W)) d f b := by
    constructor
    · exact fun h => ⟨h.code,h.mono,h.low,fun _ _ _ _ e => (h.inner _ _ _ _ e).2,
        fun _ _ _ e => (h.ends _ _ _ e).2⟩
    intro h
    have v := TupleCode.below (H := H) (f := f) h.code
    exact ⟨h.code,h.mono,h.low,
      fun _ u _ _ e => ⟨DiagramCode.valid v u,h.inner _ _ _ _ e⟩,
      fun _ u _ e => ⟨DiagramCode.valid v u,h.ends _ _ _ e⟩⟩
  refine ⟨R,?_,fun j q x y v => atom _ _ v _ _⟩
  rintro b hb ⟨j,q⟩ x
  by_cases v : ∀ i, ValidDigit H (q i)
  · let s := encode b j q
    refine (atom j q v x b).trans ?_
    change Good n s ∧ W s x ↔ s.digits 0 ≤ number H n ∧ x < b ∧ PTO.Fits q x ∧
      InternalHull.Request (DiagramCode.language H A (k+2) 1) R (InternalHull.Price j q) x b
    have e : key s = q := key_encode _ _ v
    have eq : clause A (clip n W) s x ↔ x < b ∧ PTO.Fits q x ∧
        InternalHull.Request (DiagramCode.language H A (k+2) 1) R (InternalHull.Price j q) x b := by
      unfold clause price
      rw [e]
      simp only [InternalHull.Request,Answer,h]
      rfl
    rw [← eq]
    exact ⟨fun ⟨g,w⟩ => ⟨g.1,(p s s g le_rfl x).mp w⟩,fun ⟨l,c⟩ => by
      have g : Good n s := ⟨l,digit_low c.1 c.2.1⟩
      exact ⟨g,(p s s g le_rfl x).mpr c⟩⟩
  exact iff_of_false (fun t => v t.1)
    (fun t => v fun i z e => ((t.2.2.1.2 i z e).trans_lt t.2.1).trans_le hb)

def finish (H : HeadData V) (k : ℕ) (n : Num V) : Idx H k :=
  ⟨a H,0,fun i => if i = 0 then number H n else a H⟩

theorem good_finish (H : HeadData V) (k : ℕ) (n : Num V) : Good n (finish H k n) :=
  ⟨le_rfl,.inr rfl⟩

theorem le_finish (g : Good n s) : s ≤ finish H k n := by
  apply le_of_not_gt
  intro h
  rcases earlier.mp h with l|⟨_,p⟩
  · exact (le_height H s.target).not_gt l
  rcases Prod.Lex.lt_iff.mp p with l|⟨_,i,_,l⟩
  · exact (ne_of_lt l) (Subsingleton.elim _ _)
  by_cases ei : i = 0
  · subst i
    change restore (number H n) < restore (s.digits 0) at l
    have u := (DiagramCode.mark_lt (restore_valid (number H n)) _).mpr l
    rw [← place_val,← place_val,place_restore,place_restore] at u
    exact g.1.not_gt u
  · change restore (if i = 0 then number H n else a H) < restore (s.digits i) at l
    simp [ei,restore] at l

theorem extract {g : U} (h : letI := numOrder H; KeyDecode.Numbers A)
    (p : Check n A (read A g) (finish H k n))
    (clean : ∀ z, Mem V z g → ∃ t : Idx H k, Good n t ∧ ∃ x, Code A z t x) :
    ∃ (T : Fin 1 → U) (R : Edges H k),
      RowMatrix.Represents H A T R ∧ Restricted H n A R := by
  obtain ⟨R,r₀,w⟩ := realize (W := read A g) (n:=n) (H:=H) (A:=A)
    (fun _ s d _ => p s d (le_finish d))
  obtain ⟨T,l⟩ := RowRec.split A H (k+2) 1 g
  refine ⟨T,R,?_,r₀⟩
  intro j q x y _ v
  rw [w j q x y v]
  constructor
  · rintro ⟨_,z,m,c⟩
    refine ⟨z,(l _ _).mpr ⟨m,c.band⟩,c.source,c.target,fun i => ?_⟩
    change Graph.Entry V z (num A i.val) (mark H (q i))
    rw [← place_val]
    exact c.digit i
  rintro ⟨z,u,a,b,d⟩
  obtain ⟨m,v'⟩ := (l j _).mp u
  obtain ⟨t,e,w,p⟩ := clean _ m
  obtain ⟨rfl,rfl⟩ := p.matching h j a b v' d
  exact ⟨e,z,m,p⟩

#print axioms extract
end OmegaY.PTO.Gap.Thin.ParameterRows
