import PanelA.Replies

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! The number-code of a board is canonical if it equals its record
on 0,...,length. Inactive slots contain a zero word. In the active
slots only used fields are retained. -/
open Encodable
open scoped Classical

def compact (x : ℕ) :=
  let u := x.unpair.2
  let a := u.unpair.2
  let b := a.unpair.2
  if x.unpair.1=0 then 0 else Nat.pair 1 (Nat.pair u.unpair.1
    (Nat.pair (if a.unpair.1=0 then 0 else 1)
      (if b.unpair.1=0 then 0 else Nat.pair 1 b.unpair.2)))

def cleanAt (s i : ℕ) := compact (item genuine s i)

def clean (s : ℕ) :=
  Nat.pair (raw genuine s) (Nat.pair (tip genuine s)
    (encode ((List.range ((History.diagram (raw genuine s)).length+1)).map (cleanAt s))))

theorem compact_pr : Primrec compact := by
  have l : Primrec (fun i => Nat.unpair i |>.1) := Primrec.fst.comp Primrec.unpair
  have r : Primrec (fun i => Nat.unpair i |>.2) := Primrec.snd.comp Primrec.unpair
  have a := r.comp r
  have b := r.comp a
  exact Primrec.ite (Primrec.eq.comp l (Primrec.const 0)) (Primrec.const 0)
    (Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp (l.comp r)
      (Primrec₂.natPair.comp
        (Primrec.ite (Primrec.eq.comp (l.comp a) (Primrec.const 0))
          (Primrec.const 0) (Primrec.const 1))
        (Primrec.ite (Primrec.eq.comp (l.comp b) (Primrec.const 0)) (Primrec.const 0)
          (Primrec₂.natPair.comp (Primrec.const 1) (r.comp b))))))

theorem cleanAt_pr : Primrec₂ cleanAt := by
  have r : Primrec (fun i => Nat.unpair i |>.2) := Primrec.snd.comp Primrec.unpair
  have t : Primrec (fun i => table genuine i) := r.comp r
  have a : Primrec (fun p : ℕ × ℕ => item genuine p.1 p.2) :=
    (nth_rec.comp (t.comp Primrec.fst) Primrec.snd).of_eq
      fun p => (nth_std _ _).symm
  exact Primrec₂.mk (compact_pr.comp a)

theorem clean_pr : Primrec clean := by
  have l : Primrec (fun i => raw genuine i) := Primrec.fst.comp Primrec.unpair
  have t : Primrec (fun i => tip genuine i) := l.comp (Primrec.snd.comp Primrec.unpair)
  exact Primrec₂.natPair.comp l (Primrec₂.natPair.comp t (Primrec.encode.comp
    (Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.list_length.comp (History.diagram_pr.comp l)))) cleanAt_pr)))

abbrev normalizeBoard := lift clean_pr.to_comp
theorem normalizeBoard_def : DefArrow normalizeBoard := lift_def _
@[simp] theorem clean_std (s : ℕ) : normalizeBoard genuine s=clean s := eval_lift _ _

def Normalize (A : World) (s : A.N) := normalizeBoard A s=s
theorem Normalize_def {Γ : Context} {s : Value Γ} (h0 : Term Γ s) :
    Def Γ (fun A w => Normalize A (s A w)) := by
  unfold Normalize
  route_form

structure Identical (A : World) (s t i : A.N) : Prop where
  on : Moves.on A s i ↔ Moves.on A t i
  slot : Moves.on A s i → slot A s i=slot A t i
  start : Moves.on A s i → (start A s i ↔ start A t i)
  hot : Moves.on A s i → (Moves.hot A s i ↔ Moves.hot A t i)
  rho : Moves.on A s i → Moves.hot A s i → rho A s i=rho A t i

theorem Identical_iff {A : World} {s t i : A.N} : Identical A s t i ↔
    (on A s i ↔ on A t i) ∧
    (on A s i → slot A s i=slot A t i) ∧
    (on A s i → (start A s i ↔ start A t i)) ∧
    (on A s i → (hot A s i ↔ hot A t i)) ∧
    (on A s i → hot A s i → rho A s i=rho A t i) := by
  constructor
  · intro t;exact ⟨t.on,t.slot,t.start,t.hot,t.rho⟩
  rintro ⟨v0,v1,v2,v3,v4⟩
  exact ⟨v0,v1,v2,v3,v4⟩

theorem Identical_def {Γ : Context} {s t i : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) (h2 : Term Γ i) :
    Def Γ (fun A w => Identical A (s A w) (t A w) (i A w)) := by
  simp only [Identical_iff]
  route_form

structure Same (A : World) (s t : A.N) : Prop where
  raw : raw A s=raw A t
  tip : tip A s=tip A t
  item : ∀ i, Identical A s t i

theorem Same_iff {A : World} {s t : A.N} : Same A s t ↔
    (raw A s=raw A t) ∧
    (tip A s=tip A t) ∧
    (∀ i, Identical A s t i) := by
  constructor
  · intro t;exact ⟨t.raw,t.tip,t.item⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem Same_def {Γ : Context} {s t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ t) :
    Def Γ (fun A w => Same A (s A w) (t A w)) := by
  simp only [Same_iff]
  route_form

def LowCopy (A : World) (k _s u t : A.N) :=
  ∀ i, i<φ A k (P A k) → Identical A u t i
theorem LowCopy_def {Γ : Context} {k s u t : Value Γ} (h0 : Term Γ k) (_h1 : Term Γ s) (h2 : Term Γ u) (h3 : Term Γ t) :
    Def Γ (fun A w => LowCopy A (k A w) (s A w) (u A w) (t A w)) := by
  unfold LowCopy
  route_form

structure Step (A : World) (s k u t : A.N) : Prop where
  canonical : Normalize A t
  reply : Reply A s k t
  supply : Supply A k s u
  low : LowCopy A k s u t

theorem Step_iff {A : World} {s k u t : A.N} : Step A s k u t ↔
    (Normalize A t) ∧
    (Reply A s k t) ∧
    (Supply A k s u) ∧
    (LowCopy A k s u t) := by
  constructor
  · intro t;exact ⟨t.canonical,t.reply,t.supply,t.low⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem Step_def {Γ : Context} {s k u t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ k) (h2 : Term Γ u) (h3 : Term Γ t) :
    Def Γ (fun A w => Step A (s A w) (k A w) (u A w) (t A w)) := by
  simp only [Step_iff]
  route_form

#print axioms normalizeBoard_def
#print axioms Step_def

end
end GapStudy.ThreeSort.Local.Arith.Moves


