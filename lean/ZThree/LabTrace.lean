import ZThree.ReplyExists

/-! A backwards finite trace. Level n is the starting board and
level zero the failure. An extra initial step appends one entry
to each table. The flag relation contains all the positive top
requests. No uniqueness of traces is needed. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y z : X → Obj D} {a b : X → M.N}
    (t : History.TrueArithmetic M)
open scoped Arith.Moves
open Arith.Moves hiding slot
open Branch
local notation "A" => digits D t
variable {d s u w g h i j : Obj D}

noncomputable section

def traceCode (D : Basis M) [OrderedBasis D] (n : M.N) (r e f : Obj D) :=
  pair (pair (natObj D n) (pair r e)) f

def depth (w : Obj D) : M.N := digit (fstOf (fstOf w))
def states (w : Obj D) := fstOf (sndOf (fstOf w))
def events (w : Obj D) := sndOf (sndOf (fstOf w))
def calls (w : Obj D) := sndOf w
def state (w : Obj D) (i : M.N) : Obj D := getN (states w) i
def block (w : Obj D) (i : M.N) : M.N := sheet (getN (events w) i)
def supplier (w : Obj D) (i : M.N) : Obj D := sndOf (getN (events w) i)
def Encoded (w : Obj D) := w=traceCode D (depth w) (states w) (events w) (calls w)

def ChallengeAt (v : Generic W K P) (G : Obj D) (θ : Query) (w : Obj D) (n : M.N) :=
  Call t v G θ (calls w) (state w n) (block w n) (supplier w n)

def Playback (v : Generic W K P) (G : Obj D) (θ : Query) (b r w : Obj D) :=
  ∀ n : (A).N, n < depth w → ChallengeAt t v G θ w (n+1) ∧
    Update t v b r (state w (n+1)) (block w (n+1)) (supplier w (n+1)) (state w n)

def Lost (v : Generic W K P) (G : Obj D) (θ : Query) (b r w : Obj D) :=
  ¬Good t G (state w D.B.zero) ∨
    ChallengeAt t v G θ w D.B.zero ∧ ¬Answerable t v b r (state w D.B.zero)
      (block w D.B.zero) (supplier w D.B.zero)

def Fault (v : Generic W K P) (G : Obj D) (θ : Query) (b r d w : Obj D) :=
  Encoded w ∧ state w (depth w)=d ∧ Playback t v G θ b r w ∧ Lost t v G θ b r w

theorem cert_traceCode (h : Numeric H τ a) (p : Datum H τ x)
    (q : Datum H τ y) (u : Datum H τ z) :
    Datum H τ (fun s => traceCode D (a s) (x s) (y s) (z s)) :=
  (h.pair (p.pair q)).pair u

theorem cert_depth (h : Datum H τ x) : Numeric H τ (fun s => depth (x s)) := h.first.first.digit
theorem cert_states (h : Datum H τ x) : Datum H τ (fun s => states (x s)) := h.first.second.first
theorem cert_events (h : Datum H τ x) : Datum H τ (fun s => events (x s)) := h.first.second.second
theorem cert_calls (h : Datum H τ x) : Datum H τ (fun s => calls (x s)) := h.second

theorem cert_state (h : Datum H τ x) (p : Numeric H τ a) :
    Datum H τ (fun s => state (x s) (a s)) := (cert_states h).fetch p

theorem cert_block (h : Datum H τ x) (p : Numeric H τ a) :
    Numeric H τ (fun s => block (x s) (a s)) :=
  cert_sheet ((cert_events h).fetch p)

theorem cert_supplier (h : Datum H τ x) (p : Numeric H τ a) :
    Datum H τ (fun s => supplier (x s) (a s)) := ((cert_events h).fetch p).second

theorem cert_Encoded (h : Datum H τ x) : Ground H τ (fun s => Encoded (x s)) := by
  unfold Encoded
  lab_form

end
#print axioms cert_Encoded

variable [_root_.Countable M.R] [_root_.Countable M.F]

theorem cert_ChallengeAt (p : Datum H τ x) (k : Numeric H τ a) :
    Statement H τ (fun v φ _ s => ChallengeAt t v G φ (x s) (a s)) :=
  cert_Call t (cert_calls p) (cert_state p k) (cert_block p k) (cert_supplier p k)

theorem cert_Playback (q : Datum H τ x) (p : Datum H τ y) :
    Statement H τ (fun v φ b s => Playback t v G φ b (x s) (y s)) := by
  unfold Playback
  lab_form

theorem cert_Lost (q : Datum H τ x) (p : Datum H τ y) :
    Statement H τ (fun v φ b s => Lost t v G φ b (x s) (y s)) :=
  (cert_Good t (cert_state p Numeric.zero)).neg.or
    ((cert_ChallengeAt t p Numeric.zero).and (cert_Answerable t q
      (cert_state p Numeric.zero) (cert_block p Numeric.zero)
      (cert_supplier p Numeric.zero)).neg)

theorem cert_Fault (r : Datum H τ x) (p : Datum H τ y) (h : Datum H τ z) :
    Statement H τ (fun v φ b s => Fault t v G φ b (x s) (y s) (z s)) := by
  unfold Fault
  lab_form

def program (H : Gauge W K P G) : Spec H where
  legal v _ b i d := Visible t v b i d
  fault v θ b i d w := Fault t v G θ b i d w
  request _ _ _ _ x d := Report t x d
  legalStmt := legal_written t H
  faultStmt := cert_Fault t (Datum.var (x:=id) (τ:=OneArg D) rfl).fst.fst
    (Datum.snd _ _).fst (Datum.snd _ _)
  requestStmt := request_written t H

theorem actual (H : Gauge W K P G) : ∃ φ ψ, Engine.Implements G φ (program t H).row ∧
    Engine.Tests G ψ (program t H).request := by
  obtain ⟨φ,h⟩ := (program t H).program
  obtain ⟨ψ,e⟩ := (program t H).asking
  exact ⟨φ,ψ,h,e⟩

#print axioms actual
end GapStudy.ThreeSort.Local.Obj.Lab
