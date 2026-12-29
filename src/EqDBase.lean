import Regressions
import Obligations.AssumptionSettlement
import Obligations.SolidaryRecourse
import Obligations.SuretyRefund

set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.Surety (Moment)


def stamp (e : Event) : Moment := ⟨e.day,e.order⟩
def midnight (day : Nat) : Moment := ⟨day+1,0⟩

theorem dayCut (e : Event) (day : Nat) :
    (stamp e).before (midnight day) = true ↔ e.day ≤ day := by
  simp [stamp,midnight,Moment.before,Nat.not_lt_zero,Nat.lt_succ_iff]

theorem timeOrder (x e : Event) :
    (stamp x).before (stamp e) = Life.before x e := by
  apply Bool.eq_iff_iff.mpr
  simp [stamp,Moment.before,Life.before,beq_iff_eq]


theorem endCut (e : Event) (day last : Nat) (bound : e.day = day → e.order ≤ last) :
    (Moment.mk day last).before (stamp e) = false ↔ e.day ≤ day := by
  simp [stamp,Moment.before]
  exact fun _ eq => bound eq.symm

theorem strictPrefix {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {xs ys : List Event} {e : Event} (atRow : a.h.events = xs ++ e :: ys)
    (money : e.fact ≠ .opened) :
    prior a.h e = ⟨a.h.terms,e.day,xs⟩ ∧
    (∀ x ∈ xs, (stamp x).before (stamp e) = true) ∧
    ∃ b, Ledger.run a.h.terms (qualify a.rules) (.initial a.h.terms) xs = .ok b ∧
      Ledger.priorHistory a.h.terms b e = prior a.h e := by
  obtain ⟨h,_,earlier,b,_,s,t,_⟩ := causal ((graph _ _).mp ok) atRow money
  exact ⟨h,fun x hx => by rw [timeOrder]; exact earlier x hx,b,s,t⟩


def enquire (i : Input) (id : Nat) (p : Path) :
    Except Model.Error (Nat × Nat × Except Gap Claim) :=
  (Model.evaluate i).map fun a => (a.book.remaining,a.book.excess,a.review id p)

theorem bare {a : Answer} {id : Nat} {p : Path} {c : Claim}
    (ok : a.review id p = .ok c) :
    Ledger.review a.book id (some p) = .ok c ∧
    ∃ l, a.book.lookup id = some l ∧ fits a.h a.rules l p = true := by
  unfold Answer.review Model.review at ok
  split at ok
  · contradiction
  split at ok
  · exact ⟨ok,_,by assumption,by assumption⟩
  contradiction

theorem unsupported (a : Answer) (id x : Nat) :
    (∀ c, a.review id .repeatRegress ≠ .ok c) ∧
    (∀ c, a.review id (.agreedSubstitute x) ≠ .ok c) := by
  constructor <;> intro c h <;> obtain ⟨_,_,_,bad⟩ := bare h <;> cases bad

theorem noStack {a : Answer} {id : Nat} {p alt : Path} {c : Claim}
    {row : Line} {who : Nat} {why : String}
    (ok : a.review id p = .ok c) (mem : row ∈ a.book.entries)
    (actual : row.flow = .reimbursement id alt who why)
    (same : alt.pool = p.pool) :
    alt = p ∧ c.due + c.recovered = c.limit ∧ c.recovered = a.book.reimbursed id p.pool := by
  have r := (bare ok).1
  have s := review_sound r
  exact ⟨exclusive_path r mem actual same,s.2.2.2.1,s.2.2.1⟩

theorem accounting {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {l : Line} (mem : l ∈ a.book.entries) :
    a.book.remaining + a.book.credited = i.raw.terms.principal ∧
    a.book.credited + a.book.excess = a.book.cash + a.book.offset ∧
    a.book.reimbursed l.event.id .credited ≤ l.credited ∧
    a.book.reimbursed l.event.id .excess ≤ l.excess ∧
    a.book.reimbursed l.event.id .credited + a.book.reimbursed l.event.id .excess ≤ l.received := by
  have d := (graph _ _).mp ok
  have t := ((Timeline.prepare_iff _ _).mp d.prepared).2.2
  exact ⟨by rw [show i.raw.terms = a.h.terms from (congrArg History.terms t : (Timeline.project i.raw).terms = a.h.terms)] <;>
            exact (Ledger.balance d.money).1,
         (Ledger.balance d.money).2.1, Ledger.recovery_bound d.money mem⟩

theorem noCreditor {i : Input} {a : Answer} (ok : Model.evaluate i = .ok a)
    {e : Event} (mem : e ∈ a.h.events) {toWho whom n : Nat} :
    e.fact ≠ .paid a.h.terms.creditor toWho whom n :=
  VChecks.rejectCreditor ((graph _ _).mp ok).prepared mem

theorem postedSeparately {t : Terms} {q : Qualifier} {u v : Book} {e : Event}
    {payer payee whom holder x ref : Nat} {p : Path} {s : String}
    (ok : step t q u e = .ok v) (ep : e.fact = .paid payer payee whom x)
    (dq : q (priorHistory t u e) u e = .reimburse ref p holder s) :
    v.remaining = u.remaining ∧ v.received = u.received ∧ v.excess = u.excess ∧
    v.reimbursed ref p.pool = u.reimbursed ref p.pool + x :=
  reimbursement_step ok ep dq

end Compare.D
