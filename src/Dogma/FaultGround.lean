import Dogma.ForceBurden
import Dogma.FaultBurden
set_option autoImplicit false
namespace Dogma.Redress.Fault.Ground
open Proof (subject)

structure Record (v : Strength) (a : File) (t : Moment) : Prop where
  valid : Regular a t
  act : a.breach.kind≠.none
  wrong : visible a.wrongful (record a.close t)=.yes
  obstacles : a.events.any (defective a.breach (record a.close t) v)=false

def effort (a : File) (t : Moment) := care a.review (record a.close t)
def observed (a : File) (t : Moment) := degree a (record a.close t)
def prevented (v : Strength) (a : File) (t : Moment) :=
  a.events.any (force v a.breach (record a.close t))

theorem result (u v a t) (ok : Record v a t) :
    resolve u v a t=responsibility (standard u a.facts a.breach.event)
      (effort a t) (observed a t) (prevented v a t) (locked a.close t) := by
  simp [resolve,ok.valid.1,ok.valid.2.1,ok.valid.2.2,ok.act,ok.wrong,ok.obstacles,effort,observed,prevented]

theorem culpable (u v a t) (ok : Record v a t) (regime : standard u a.facts a.breach.event=.fault) :
    resolve u v a t=.culpable ↔ (effort a t=.unknown ∨ effort a t=.no) ∧
      (∃ g, observed a t=some g) ∧ prevented v a t=false := by
  rw [result u v a t ok,regime,established]
  cases observed a t <;> simp

theorem keeper (u v a t g) (ok : Record v a t)
    (regime : standard u a.facts a.breach.event=.grave)
    (consistent : effort a t=.unknown ∨ effort a t=.no) (found : observed a t=some g)
    (possible : prevented v a t=false) :
    liable (resolve u v a t)=.yes ↔ g=.gross ∨ g=.deliberate := by
  rw [result u v a t ok,regime,found,possible]
  rcases consistent with w|w <;> rw [w] <;> cases g <;> simp [responsibility,liable]

theorem atRisk (d g p) (ok : d≠Evidence.conflict) (no : d=.yes → g=none) :
    liable (responsibility .risk d g p true)=.yes ↔ p=false := by
  cases g with
  | none => cases d <;> cases p <;> first | contradiction | decide
  | some g => cases d <;> cases p <;> simp_all [responsibility,liable]

theorem trade (u v a t) (ok : Record v a t)
    (regime : standard u a.facts a.breach.event=.risk)
    (consistent : effort a t≠.conflict) (no : effort a t=.yes → observed a t=none)
    (closed : locked a.close t=true) :
    liable (resolve u v a t)=.yes ↔ ¬∃ e ∈ a.events, force v a.breach (record a.close t) e=true := by
  rw [result u v a t ok,regime,closed,atRisk _ _ _ consistent no]
  simp only [prevented,← Bool.not_eq_true,List.any_eq_true]

theorem businessLoss (u v a t l b) (ok : Record v a t)
    (regime : standard u a.facts a.breach.event=.risk)
    (consistent : effort a t≠.conflict) (no : effort a t=.yes → observed a t=none)
    (closed : locked a.close t=true) :
    award u v a t l=some b ↔
      subject u a t .force=some (a.breach.debt.debtor,a.breach.event) ∧
      (¬∃ e ∈ a.events, force v a.breach (record a.close t) e=true) ∧
      Interest a.breach t l ∧ l.id≠a.breach.debt.key ∧ newDuty a.breach l=b := by
  have eq := trade _ _ _ _ ok regime consistent no closed
  constructor
  · intro h
    obtain ⟨reason,other⟩ := (attach ..).mp h
    exact ⟨(Proof.assigned _ _ _ _ _ _ h).1,eq.mp reason,other⟩
  · rintro ⟨_,h,g⟩
    exact (attach ..).mpr ⟨eq.mpr h,g⟩
end Dogma.Redress.Fault.Ground
