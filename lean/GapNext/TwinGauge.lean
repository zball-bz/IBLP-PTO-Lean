import GapNext.TwinRead

/-! Local ranks do not increase during terminal preparations and strictly decrease on every actual truncation. An empty domain starts the iteration. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

structure Gauge where
  domain : ℕ → Scores → Prop
  tick : ℕ → Scores → O
  limit : O
  bounded : ∀ {n D}, domain n D → tick n D < limit
  trim : ∀ {n D}, domain n D → ∀ {m}, m≤n → domain m D
  drops : ∀ {n D}, domain n D → ∀ {m}, m<n → tick m D < tick n D
  transfer : ∀ {n D E}, domain n D → Agree n D E → domain n E ∧ tick n E=tick n D
  prepare : ∀ {u D c k j}, domain (u+1) D → Fire D u c k j →
    domain (u+(u-c)+1) (D.copy c u k j) ∧ tick (u+(u-c)+1) (D.copy c u k j)≤tick (u+1) D

namespace Gauge
variable (G : Gauge)
noncomputable section

def start : Gauge where
  domain _ _ := False
  tick _ _ := 0
  limit := 0
  bounded h := h.elim
  trim h := h.elim
  drops h := h.elim
  transfer h := h.elim
  prepare h := h.elim

theorem cut (e : G.domain n D) (l : m≤n) : G.tick m D≤G.tick n D :=
  l.lt_or_eq.elim (fun p => (G.drops e p).le) (fun h => h ▸ le_rfl)

theorem restrict (e : G.domain n D) (l : m≤n) (q : Agree m D E) :
    G.domain m E ∧ G.tick m E≤G.tick n D := by
  have p := G.transfer (G.trim e l) q
  exact ⟨p.1,p.2.trans_le (G.cut e l)⟩

def localTick (n : ℕ) (D : Scores) (z : ℕ) := G.tick (width n D z) (slice D z)

def tracks (n : ℕ) (D : Scores) (z : ℕ) := G.domain (width n D z) (slice D z)
end

structure Fits (n : ℕ) (D : Scores) : Prop where
  d : Shape n D
  read : ∀ {z}, Second n D z → G.tracks n D z

theorem Fits.trim {G : Gauge} (g : G.Fits n D) (l : m≤n) : G.Fits m D :=
  ⟨g.d.trim l, fun s => G.trim (g.read (second_mono s l)) (g.d.trim_width s.last l)⟩

theorem cutTick (g : G.Fits n D) (l : m≤n) (s : Second m D z) :
    G.localTick m D z≤G.localTick n D z :=
  G.cut (g.read (second_mono s l)) (g.d.trim_width s.last l)

theorem readTick (g : G.Fits n D) (w : Agree n D E) (s : Second n D z) :
    G.tracks n E z ∧ G.localTick n E z=G.localTick n D z := by
  have v := s.last
  have q := le_antisymm (w.width_le g.d.toCore v) (Agree.width_le w.symm (w.shape g.d).toCore v)
  unfold tracks localTick
  rw [←q]
  exact G.transfer (g.read s) (w.slice (width_bound v D))

theorem Fits.transfer {G : Gauge} (g : G.Fits n D) (w : Agree n D E) : G.Fits n E :=
  ⟨w.shape g.d,fun s => (G.readTick g w (Agree.second w.symm s)).1⟩

#print axioms readTick
end Gauge
end Twin
end GapStudy.GapNext.Leaf
