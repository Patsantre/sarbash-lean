import Dogma.BankByKindPayment
import Dogma.GuaranteeSettleTests

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.BankByKind.Tests
open Guarantee.Call Guarantee.Review Guarantee.Ledger Guarantee.Settlement

def simple (a : Asset) : Features := ⟨.no,.no,.no,some a⟩
def sample (a : Asset) (asked : Nat := 80) (price : Price := .fixed 100) : Case :=
  ⟨Trial.main price a,{amended with subject:=a,requested:=asked},
    Recourse.time,silent,simple,.silent⟩

def payment (a : Asset) (n : Nat) : Item Payment :=
  let e := Ledger.money 9 14 2 8 n
  {e with what:={e.what with asset:=a}}

def bonds : Asset := .bonds 4
def issue := sample bonds
def received := payment bonds 40
def changed (f : Features → Features) : Case :=
  {issue with source:=fun a => if a=bonds then f (simple a) else simple a}

theorem objects :
    qualify (.individual 4)=none ∧ qualify (.otherSecurity 4)=none ∧
    qualify (.goods 4)=some (.genericGoods 4) ∧
    (sample (.shares 4) 80 (.fixed 80)).book (payment (.shares 4) 80)=
      some ⟨.shares 4,80,0,0,.adaptation⟩ ∧
    (sample bonds 80 (.fixed 80)).book (payment bonds 80)=
      some ⟨bonds,80,0,0,.adaptation⟩ ∧
    (sample (.genericGoods 4) 80 (.fixed 80)).book (payment (.genericGoods 4) 80)=
      some ⟨.genericGoods 4,80,0,0,.adaptation⟩ ∧
    (sample (.money 4) 80 (.fixed 80)).book (payment (.money 4) 80)=
      some ⟨.money 4,80,0,0,.amount 4 80⟩ := by
  repeat' first | apply And.intro | rfl

theorem residues :
    issue.book received=some ⟨bonds,40,60,40,.adaptation⟩ ∧
    issue.book (payment bonds 80)=some ⟨bonds,80,20,0,.adaptation⟩ ∧
    issue.paidInFull (payment bonds 80)=some false ∧
    issue.book (payment bonds 81)=none ∧ issue.book (payment bonds 0)=none ∧
    (sample bonds 100).paidInFull (payment bonds 100)=some true ∧
    (sample bonds 100).paidInFull (payment bonds 99)=some false ∧
    {issue with risk:=.insurance}.book received=some ⟨bonds,40,60,40,.excluded⟩ ∧
    (sample bonds 80 (Trial.move 120)).book received=some ⟨bonds,40,80,40,.adaptation⟩ ∧
    (sample bonds 80 (Trial.move 120)).book {received with time:=⟨13,2⟩}=
      some ⟨bonds,40,60,40,.adaptation⟩ ∧
    (sample bonds 80 Trial.left).book received=none := by
  repeat' first | apply And.intro | rfl

def openEntry := changed fun x => {x with constitutiveEntry:=.unknown}
def registry := changed fun x => {x with constitutiveEntry:=.yes}
def disputed := changed fun x => {x with constitutiveEntry:=.conflict}
def messenger := changed fun x => {x with extraAddressee:=.yes}
def deed := changed fun x => {x with extraInstrument:=.yes}
def valueOnly := changed fun x => {x with nominalUnit:=some (.money 4)}
def missingUnit := changed fun x => {x with nominalUnit:=none}
def mixed := changed fun x => {x with nominalUnit:=none,constitutiveEntry:=.yes}



theorem separate :
    let s : Scheme (List Property) Property := ⟨id,properties openEntry.source⟩
    s.preview (.otherSecurity 4) []=none ∧ s.preview (.individual 4) []=none ∧
    s.preview (.bonds 4) [.sameUnit]=some .ordinary ∧
    s.preview (.bonds 4) [.receiptAlone,.receiptAlone]=some .unknown ∧
    s.preview (.bonds 5) [.receiptAlone]=some .ordinary ∧
    s.preview (.bonds 4) [.currency]=some .adapt ∧
    s.preview (.money 4) [.currency]=some .ordinary ∧
    (openEntry.report received).nominal=some (some 100) ∧
    (valueOnly.report received).nominal=none ∧
    (missingUnit.report received).nominal=none ∧
    ((sample bonds 80 Trial.left).report received).nominal=some none := by
  repeat' first | apply And.intro | rfl

theorem localRules :
    issue.mode (.aspect .interest)=.adapt ∧ issue.pending=[] ∧
    issue.interest Ceiling.lateness=none ∧
    (sample (.money 4)).interest Ceiling.lateness=some 120 ∧
    (sample (.money 4)).interest {Ceiling.lateness with delay:=false}=some 0 ∧
    (openEntry.report received).obstacles=[(.aspect .supply,.unknown)] ∧
    (registry.report received).obstacles=[(.aspect .supply,.adapt)] ∧
    (disputed.report received).obstacles=[(.aspect .supply,.conflict)] ∧
    openEntry.mode .ceiling=.ordinary ∧ openEntry.mode .paymentEnd=.unknown ∧
    mixed.mode .ceiling=.unknown ∧ mixed.mode (.aspect .supply)=.adapt ∧
    valueOnly.mode .ceiling=.adapt ∧ missingUnit.mode .ceiling=.unknown ∧
    missingUnit.book received=none ∧ valueOnly.book received=none ∧
    messenger.pending=[.aspect .notification] ∧ messenger.book received=none ∧
    deed.pending=[.examination,.aspect .writing] ∧ deed.documents=none ∧
    deed.book received=none ∧ openEntry.book received=none ∧
    registry.book received=none ∧ disputed.book received=none := by
  repeat' first | apply And.intro | rfl

def oral := {issue with request:={issue.request with form:=.oral}}
def addressed := note 13 1
theorem beforePayment :
    openEntry.documents=some true ∧ openEntry.notice [addressed]=some true ∧
    openEntry.notice []=some false ∧
    openEntry.notice [{addressed with recipient:=4}]=some false ∧
    openEntry.notice [{addressed with demand:=9}]=some false ∧
    openEntry.notice [{addressed with time:=⟨11,0⟩}]=some false ∧
    messenger.notice [addressed]=none ∧
    oral.mode (.aspect .writing)=.ordinary ∧ oral.documents=some false ∧
    oral.book received=none := by
  repeat' first | apply And.intro | rfl

def askOther := {issue with request:={issue.request with subject:=.bonds 5}}
def wrongEdition :=
  {issue with file:={issue.file with dispatched:=
    (Trial.main (.fixed 101) bonds).dispatched}}
def wrongPerson := {received with what:={received.what with beneficiary:=2}}

theorem rejection :
    (askOther.report received).demandMatches=false ∧
    (askOther.report received).paymentMatches=true ∧ askOther.book received=none ∧
    (openEntry.report (payment (.bonds 5) 40)).paymentMatches=false ∧
    (openEntry.report (payment (.bonds 5) 40)).obstacles=[(.aspect .supply,.unknown)] ∧
    issue.book (payment (.bonds 5) 40)=none ∧ issue.book (payment (.shares 4) 40)=none ∧
    issue.book (payment (.money 4) 40)=none ∧
    (sample (.genericGoods 4)).book (payment (.genericGoods 5) 40)=none ∧
    issue.book wrongPerson=none ∧ issue.book {received with deal:=6}=none ∧
    issue.book {received with what:={received.what with call:=9}}=none ∧
    issue.book {received with what:={received.what with received:=false}}=none ∧
    issue.book {received with time:=⟨11,1⟩}=none ∧
    issue.book {received with time:=⟨11,2⟩}=some ⟨bonds,40,60,40,.adaptation⟩ ∧
    (wrongEdition.report received).recorded=true ∧
    (wrongEdition.report received).issued=false ∧ wrongEdition.book received=none := by
  repeat' first | apply And.intro | rfl



theorem fork :
    let s := rules openEntry.source
    let w := fun (c : Case) i => properties c.source bonds i == Evidence.yes
    (s.Allows bonds (.aspect .supply) (w issue) ∧
      s.Fits bonds (.aspect .supply) (w issue)) ∧
    (s.Allows bonds (.aspect .supply) (w registry) ∧
      ¬ s.Fits bonds (.aspect .supply) (w registry)) ∧
    issue.book received=some ⟨bonds,40,60,40,.adaptation⟩ ∧
    registry.book received=none := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,rfl,rfl⟩
  · intro i h
    cases i <;> rfl
  · intro i h
    change i ∈ [Property.sameUnit,.receiptAlone] at h
    simp at h
    rcases h with rfl|rfl <;> rfl
  · intro i h
    cases i <;> rfl
  · intro all
    have bad : false=true := all .receiptAlone (by decide)
    contradiction



theorem refute :
    (¬ ∀ c d : Case, c.flags=d.flags → c.mode (.aspect .supply)=d.mode (.aspect .supply)) ∧
    (¬ ∀ (c : Case) (e : Item Payment), c.pending=[] → c.request.subject=c.asset →
        e.what.asset=c.asset → ∃ z, c.book e=some z) ∧
    (¬ ∀ (c : Case) (e : Item Payment), transfer c.file c.request e c.cut=true →
        (∀ r ∈ Case.steps, c.mode r≠.adapt) → ∃ z, c.book e=some z) := by
  refine ⟨?_,?_,?_⟩
  · intro all
    have same : openEntry.flags=registry.flags := by funext k; cases k <;> rfl
    have bad : Mode.unknown=.adapt := all openEntry registry same
    contradiction
  · intro all
    obtain ⟨z,h⟩ := all issue wrongPerson rfl rfl rfl
    change none=some z at h
    contradiction
  · intro all
    have clear : ∀ r ∈ Case.steps, openEntry.mode r≠.adapt := by
      intro r m
      simp [Case.steps,relevant] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨z,h⟩ := all openEntry received rfl clear
    change none=some z at h
    contradiction




theorem expiry :
    let x := {sample bonds 100 with cut:=⟨21,2⟩}
    let a := {payment bonds 100 with time:=⟨20,1⟩}
    let b := {a with time:=⟨21,1⟩}
    x.paidInFull a=some true ∧ x.book b=some ⟨bonds,100,0,0,.adaptation⟩ ∧
      x.paidInFull b=none := by
  exact ⟨rfl,rfl,rfl⟩


theorem witness :
    issue.Facts received 100 ∧
    issue.Columns received 100 ⟨bonds,40,60,40,.adaptation⟩ := by
  obtain ⟨n,h,k⟩ := (Case.book_iff issue received _).mp residues.1
  have size : n=100 := (fixedAmount ..).mp h.2.2.1
  exact size ▸ And.intro h k

end Dogma.Guarantee.BankByKind.Tests
