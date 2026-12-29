import Dogma.OffsetLocal
import Dogma.StayMutual
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.LocalKey
def labels (d : Pair) : Index :=
  ⟨d.passive.b.key,d.passive.b.deal,d.active.b.key,d.active.b.deal⟩

def renumber (i : Index) (a : Claim) : Claim := {a with b:=rename i a.b}
def convert (i : Index) (d : Pair) :=
  {d with active:=renumber i d.active,notice:=sign i d.notice}
def coded (f : Hearing.File) :=
  {f with d:=convert (labels f.d) f.d}

theorem unchanged (i d) : convert i (convert i d)=d := by
  simp [convert,renumber,again,LocalKey.exact]



def Tied (d : Pair) :=
  let n := d.notice.what
  d.notice.deal=d.passive.b.deal ∧ n.fromParty=d.active.b.creditor ∧
  n.toParty=d.passive.b.creditor ∧ n.active=d.active.b.key ∧ n.passive=d.passive.b.key ∧
  n.fromParty≠n.toParty ∧ d.passive.b.debtor≠n.toParty ∧
  d.passive.b.conduct=.doAct ∧ d.active.b.conduct=.doAct ∧ 0<n.amount

theorem tied_iff (d : Pair) :
    Identified (convert (labels d) d) ↔ Tied d := by
  simp only [Identified,convert,sign,renumber,rename,same,Tied]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,_,s⟩
    exact ⟨a,b,c,e,f,g,h,s⟩
  rintro ⟨a,b,c,e,f,g,h,s⟩
  exact ⟨a,b,c,e,f,g,h,by rw [e,f];exact apart (labels d),s⟩

theorem direction (i d v) :
    Direction v (convert i d) ↔ Direction v d := by rfl

theorem unchangedTime (i d v r) : operative v (convert i d) r=operative v d r := by rfl

def Admission (v : Hearing.Policy) (f : Hearing.File) (t : Moment) (ok : Bool) :=
  ok=true ∧ f.prohibited=false ∧ (v.objection=.justifiedBelief → f.reasonable=false) ∧
  Tied f.d ∧ Direction v.view.parties f.d ∧
  f.d.active.b.object=f.d.passive.b.object ∧
  ((∃ c, f.d.active.b.object=.money c) ∨ (∃ g, f.d.active.b.object=.thing g) ∧
    f.d.active.fungible=true ∧ f.d.passive.fungible=true) ∧
  ∃ r, f.d.notice.what.received=some r ∧ f.d.notice.time.through r=true ∧
    (operative v.view (Hearing.adjusted v f) r).through t=true ∧
    f.bornActive.through (Hearing.point v f r)=true ∧ f.bornPassive.through (Hearing.point v f r)=true ∧
    Clear v.view (Hearing.adjusted v f) (Hearing.point v f r)

theorem admissible (v f t ok) :
    Hearing.threshold v (coded f) t ok=true ↔ Admission v f t ok := by
  rw [Hearing.threshold_iff]
  unfold Hearing.Test Admission
  simp only [coded,tied_iff]
  cases k : v.mature <;> simp only [Hearing.point,Hearing.adjusted,k] <;> rfl

theorem possible (v f t) :
    (Hearing.verdict v (coded f) t).allows true=true ↔
      f.availableRight.allows true=true ∧ Admission v f t true :=
  (Hearing.possible ..).trans (and_congr_right' ((Hearing.threshold_iff ..).symm.trans (admissible ..)))


def run (v : Hearing.Policy) (f : Hearing.File) (other : Option Deal) (t : Moment) :
    Except Fault (Option Bal) :=
  match identify (labels f.d) ⟨f.d.notice,other⟩ with
  | .error r => .error r
  | .ok _ => .ok (Hearing.applyLimit v (coded f) t (sheet f.d).start)

theorem result (v f other t z) :
    run v f other t=.ok z ↔
      Identifies (labels f.d) ⟨f.d.notice,other⟩ ∧
      Hearing.applyLimit v (coded f) t (sheet f.d).start=z := by
  cases a : identify (labels f.d) ⟨f.d.notice,other⟩ with
  | ok n => simp [run,a,((identified ..).mp a).1]
  | error e =>
    have no : ¬Identifies (labels f.d) ⟨f.d.notice,other⟩ := by
      intro h
      have k := (identified ..).mpr ⟨h,rfl⟩
      rw [a] at k
      contradiction
    simp [run,a,no]

theorem posted (v f other t z) (h : (sheet f.d).start ≠ z) :
    run v f other t=.ok (some z) ↔
      Identifies (labels f.d) ⟨f.d.notice,other⟩ ∧
      Hearing.verdict v (coded f) t=.yes ∧ Consumed (sheet f.d).start z f.d.notice.what.amount := by
  rw [result,Hearing.success _ _ _ _ _ h]
  rfl
end Dogma.Offset.LocalKey
