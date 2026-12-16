import YNext.FanRows
import OneY.PairPTO.Power
import OneY.PairPTO.Shallow

/-! Two layers of actual parent cells. There is a spare final pair on
the lower layer and one spare terminal position on the upper layer.
A partial display is allowed to stop at an arbitrary column prefix. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
variable {X Y : Diagram} {k : Block} {r : Line} {f g F G : ℕ → ℕ}
variable {i j l m n t x y z : ℕ}


open OneY.PairPTO.Native
structure Profile where
  height : ℕ → ℕ
  low : ℕ → ℕ → Option ℕ
  high : ℕ → ℕ → Option ℕ

def ofWord (s : ZeroY.Expr) : Profile where
  height := (level (word s) 0).height
  low t := ((level (word s) 0).row t).parent
  high t := ((level (word s) 1).row t).parent

variable {P Q : Profile} {D₁ D₂ : ℕ→ℕ→ℕ} {bound bounds : ℕ→ℕ}
variable {b c p r₀ u : ℕ}

def Profile.endAt (P : Profile) (cap i : ℕ) := Twin.stop cap (P.height i)
def free (h i : ℕ) := 0< i ∧ (i≤2 ∨ B h< i)
def inert (h i : ℕ) := 0< i ∧ (i≤2 ∨ B (h+1)< i)

def Quiet (X : Diagram) (P : Profile) (D₁ : ℕ→ℕ→ℕ) (cap j v : ℕ) : Prop :=
  (line X v).count≤2 ∨ (line X v).pivot<D₁ 0 0 ∨
  ∃ i t, i<j ∧ inert (P.height i) t ∧ t≤P.endAt cap i ∧ (line X v).pivot=D₁ i t

structure Lines (X : Diagram) (D₁ : ℕ→ℕ→ℕ) (n : ℕ) (bound : ℕ→ℕ) : Prop where
  col : ∀ {j}, j<n → Track X (D₁ j) (bound j)
  lim : ∀ {j}, j<n → D₁ j (bound j) ≤ X.length
  sep : ∀ {i j}, i<j → j<n → D₁ i (bound i)<D₁ j 0

def Lower (X : Diagram) (D₁ : ℕ→ℕ→ℕ) (i j t : ℕ) :=
  Vertical X (D₁ i) (D₁ j) (A t) ∧ Vertical X (D₁ i) (D₁ j) (B (t+1))

def Upper (X : Diagram) (P : Profile) (D₁ : ℕ→ℕ→ℕ) (i j t : ℕ) :=
  Vertical X (D₁ i) (D₁ j ∘ skip (P.height i+1) (P.height j+1)) (H (P.height i+1)+t)

structure Sheet (X : Diagram) (P : Profile) (D₁ : ℕ→ℕ→ℕ) (cap n : ℕ)
    (bound : ℕ→ℕ) : Prop extends Lines X D₁ n bound where
  clear : ∀ {j t}, j<n → t≤bound j → free (P.height j) t → Quiet X P D₁ cap j (D₁ j t)
  low : ∀ {i j t}, j<n → B (t+1)≤bound j → P.low t j=some i → Lower X D₁ i j t
  high : ∀ {i j t}, j<n → t< cap → H (P.height j+1)+t≤bound j →
    P.high t j=some i → Upper X P D₁ i j t

abbrev Full (X : Diagram) (P : Profile) (D₁ : ℕ→ℕ→ℕ) (cap n : ℕ) :=
  Sheet X P D₁ cap n (P.endAt cap)

def Capped (cap : ℕ) (s : ZeroY.Expr) :=
  ∀ j, j<s.values.length → (level (word s) 1).height j≤ cap

def Reads (cap : ℕ) (s : OneY.Numeric.GeneratedExpr) (X : Diagram) :=
  Path D X ∧ Shallow 2 s.val ∧ Capped cap s.val ∧
  ∃ D₁, Full X (ofWord s.val) D₁ cap s.val.values.length

theorem inert.free (h : inert n i) : free n i :=
  ⟨h.1,h.2.imp_right ((B_strict (Nat.lt_succ_self n)).trans)⟩

theorem Lines.ord (a : Lines X D₁ n bound) (l : i<j) (p : j<n)
    (q : x≤bound i) (s : y≤bound j) : D₁ i x < D₁ j y :=
  ((a.col (l.trans p)).le q le_rfl).trans_lt
    ((a.sep l p).trans_le ((a.col p).le (Nat.zero_le y) s))

theorem Lines.below (a : Lines X D₁ n bound) (p : j<n)
    (q : x≤bound j) : D₁ j x ≤ X.length :=
  ((a.col p).le q le_rfl).trans (a.lim p)

theorem Upper.at_end (a : Upper X P D₁ i j t) (l : P.height i≤P.height j) :
    (line X (D₁ j (H (P.height j+1)+t))).pivot=D₁ i (H (P.height i+1)+t) := by
  have q := a.pivot
  rwa [Function.comp_apply,skip_top (Nat.succ_le_succ l)] at q

theorem Quiet.change (a : Quiet X P D₁ b j x) (e : line Y x=line X x) :
    Quiet Y P D₁ b j x := by unfold Quiet at *;rwa [e]

theorem Upper.change (a : Upper X P D₁ i j t)
    (l : P.height i≤P.height j)
    (e : line Y (D₁ j (H (P.height j+1)+t))=line X (D₁ j (H (P.height j+1)+t))) :
    Upper Y P D₁ i j t := by
  apply Vertical.change a
  rwa [Function.comp_apply,skip_top (Nat.succ_le_succ l)]

theorem bound_low (p : t≤P.height j) : B (t+1)≤P.endAt b j := by
  unfold Profile.endAt Twin.stop H B;omega

theorem bound_high (p : t≤b) : H (P.height j+1)+t≤P.endAt b j :=
  Nat.add_le_add_left p _

end YNext.Band
