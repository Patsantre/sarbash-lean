import Dogma.ReimbursementCostRights
import Dogma.InboxOnlyCases

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 40000
namespace Dogma.Repeat.ReimbursementCost.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open Inbox.Only (Part What)
open Inbox.Only.Cases (at30 at40 at50 at60 at70 q piece history row
  selfPaid extra applyFor restore)
open Slice.Resolution.Next (Transfer)



def wire (id n : Nat) (source := 20) (sender := 9) : Transfer :=
  ⟨id,id,17,sender,4,2,n,source,.repeatRegress⟩
def pay (id n : Nat) (source := 20) : Payment :=
  ⟨1,wire id n source,91,some (100+id)⟩
def first := pay 40 40
def second := pay 50 60
def mandate (r : Payment) : Paper :=
  ⟨100+r.wire.id,⟨1,35⟩,2,.instruction,r.day,r.wire,r.lot⟩
def hundred : Lot := ⟨91,⟨1,31⟩,2,9,100⟩
def employee : Book := ⟨[hundred],[mandate first,mandate second],[],[first,second]⟩

def file (b := employee) (pos := 80) (v := FilingReview.Reading.receipt1238)
    (payouts : List DerivedReturn.Payout := []) : Dossier :=
  ⟨{at30 with payouts:=payouts},b,{Inbox.Only.Cases.late with asOf:=⟨1,pos⟩},q v⟩

def readTitles (d : Dossier) :=
  ((review d).attributed.bind fun e => e.toOption.bind fun u => u.2.toOption).map
    fun vs => vs.map Version.titles
def glance (d : Dossier) :=
  ((review d).accounts,readTitles d)
def physical (d : Dossier) :=
  match (review d).strictResult.2 with
  | .error (.history (.history (.primary (.recovery id .wrongPersons)))) => some id
  | _ => none
def howMuch (n rest : Nat) (risk := 0) : Option Title := some ⟨2,1,some ⟨n,rest,risk⟩⟩
def result (z : Option Title) := some [[(20,z)]]
def once (d : Dossier) (ps : List Part) :=
  ((review d).attributed.bind fun e => e.toOption.bind fun u => u.2.toOption).map
    fun vs => vs.map fun v => Inbox.Only.together .exclusive v.hearing ps


def partA := row 20 (.paid 4 1 2 40)
def partB := row 22 (.paid 4 1 2 60)
def earlier := history [selfPaid,partA,partB] []
  [applyFor 40,⟨132,⟨22,1,32,4,2,60⟩⟩]
def latter := pay 50 60 22
def splitBook : Book := ⟨[hundred],[mandate first,mandate latter],[],[first,latter]⟩
def splitFile (b := splitBook) : Dossier :=
  ⟨earlier,b,Inbox.Only.Cases.late,{q .receipt1238 with costs:=[⟨20,.yes,false⟩,⟨22,.yes,false⟩]}⟩

def self (x : Payment) : Payment := ⟨1,wire x.wire.id x.wire.amount 20 2,91,none⟩
def personalBook : Book := ⟨[{hundred with holder:=2}],[],[],[self first,self second]⟩
def giftBook : Book :=
  ⟨[{hundred with owner:=9}],employee.papers.map fun p => {p with issuer:=9,kind:=.donation},
    [],employee.rows⟩
def bothBooks : Book :=
  let gift := {second with lot:=92}
  ⟨[{hundred with amount:=40},{hundred with id:=92,owner:=9,amount:=60}],
    [mandate first,{mandate gift with issuer:=9,kind:=.donation}],[],[first,gift]⟩

def at35Back := file employee 80 .receipt1238 [restore 60 35]
def closed := file employee 80 .receipt1238 [restore 60 35,restore 70 65]



theorem sameCash :
    (review (file personalBook)).factual=at50 ∧
    (review (file)).factual.base.story.raw.events=
      at30.base.story.raw.events++[row 40 (.paid 9 4 2 40),row 50 (.paid 9 4 2 60)] ∧
    physical (file)=some 40 ∧
    comparison (snapshot (file))=at50 ∧
    comparison (snapshot (file employee 40))=at40 ∧
    comparison (snapshot at35Back)=at60 ∧
    comparison (snapshot closed)=at70 ∧
    glance (file)=([⟨20,100,some 100⟩],result (howMuch 100 100)) ∧
    glance (file personalBook)=glance (file) ∧
    readTitles at35Back=result (howMuch 100 65) ∧
    readTitles closed=result (howMuch 100 0) := by
  repeat' first | apply And.intro | rfl

theorem fiveReadings :
    glance (file employee 30)=([⟨20,0,some 0⟩],result none) ∧
    readTitles (file employee 30 .filing1239)=result (howMuch 100 100 100) ∧
    glance (file employee 40)=([⟨20,40,some 40⟩],result (some ⟨2,1,none⟩)) ∧
    readTitles (file employee 40 .proportional)=result (howMuch 40 40) ∧
    readTitles (file employee 40 .firstReceipt)=result (howMuch 100 100 60) ∧
    readTitles (file employee 40 .fullReceipt)=result none ∧
    once (file employee 40) [piece 1]=some [false] := by
  repeat' first | apply And.intro | rfl

theorem donor :
    (actual (file giftBook))=(actual (file)) ∧
    glance (file giftBook)=([⟨20,100,some 0⟩],none) ∧
    glance (file bothBooks)=([⟨20,100,some 40⟩],none) ∧
    (review (file giftBook)).attributed=none ∧
    (review (file {employee with papers:=[]})).accounts=[⟨20,100,none⟩] ∧
    (review (file {employee with papers:=[]})).original.book.rows=[first,second] := by
  repeat' first | apply And.intro | rfl


theorem boundaries :
    once at35Back [piece 65]=some [true] ∧
    once at35Back [piece 66]=some [false] ∧
    once at35Back [piece 35,piece 30]=some [true] ∧
    once at35Back [piece 35,piece 35]=some [false] ∧
    once at35Back [piece 65 .substituteLosses]=some [false] ∧
    once at35Back [piece 65 .substituteRecourse]=some [false] ∧
    glance (splitFile)=([⟨20,40,some 40⟩,⟨22,60,some 60⟩],
      some [[(20,howMuch 40 40),(22,howMuch 60 60)]]) ∧
    once (splitFile) [piece 40,{piece 60 with origin:=22}]=some [true] ∧
    once (splitFile) [piece 41,{piece 59 with origin:=22}]=some [false] ∧
    once (splitFile) [piece 40,piece 60]=some [false] := by
  repeat' first | apply And.intro | rfl
def checked (d : Dossier) :=
  let i := snapshot d
  verify i.terms i.events i.book
def check (b : Book) := checked (file b)
def withSecond (r : Payment) : Book :=
  {employee with rows:=[first,r],papers:=[mandate first,mandate r]}
def withProof (p : Paper) : Book :=
  {employee with papers:=[mandate first,p]}
def drain (n : Nat) : Debit := ⟨43,⟨1,43⟩,9,91,n⟩
def short : Book := {employee with lots:=[{hundred with amount:=99}]}
def delayed : Book := {employee with lots:=[{hundred with available:=⟨1,45⟩}]}



theorem tryToReuse :
    check employee=true ∧ checked (file short 40)=true ∧
    check {short with rows:=[second]}=true ∧ check short=false ∧
    checked (splitFile {splitBook with lots:=short.lots})=false ∧
    check {employee with other:=[drain 1]}=false ∧
    check {employee with lots:=[{hundred with amount:=101}],other:=[drain 1]}=true ∧
    check {employee with lots:=[hundred,hundred]}=false ∧
    check {employee with rows:=[first,first]}=false ∧
    check {employee with lots:=[{hundred with available:=⟨1,40⟩}]}=false ∧
    checked (file delayed 40)=false ∧ check delayed=false ∧
    check {employee with
      lots:=[{hundred with amount:=101}],rows:=[first,pay 50 61],papers:=[mandate first,mandate (pay 50 61)]}=false := by
  decide



theorem tryToSubstitute :
    check (withProof {mandate second with issuer:=9})=false ∧
    check (withProof {mandate second with kind:=.donation})=false ∧
    check (withProof {mandate second with issued:=⟨1,50⟩})=false ∧
    check (withProof {mandate second with issued:=⟨1,51⟩})=false ∧
    check (withProof {mandate second with wire:=first.wire})=false ∧
    check (withProof {mandate second with wire:={second.wire with payer:=8}})=false ∧
    check (withProof {mandate second with wire:={second.wire with order:=49}})=false ∧
    check (withProof {mandate second with wire:={second.wire with amount:=59}})=false ∧
    check (withProof {mandate second with wire:={second.wire with source:=22}})=false ∧
    check (withProof {mandate second with lot:=90})=false ∧
    check (withProof {mandate second with day:=2})=false ∧
    check {employee with papers:=employee.papers++[mandate second]}=false ∧
    check {employee with lots:=[{hundred with owner:=9}]}=false ∧
    check {employee with lots:=[{hundred with holder:=8}]}=false := by
  decide


theorem wrongTarget :
    check (withSecond {second with wire:={second.wire with payer:=8}})=false ∧
    check (withSecond {second with wire:={second.wire with debtor:=3}})=false ∧
    check (withSecond {second with wire:={second.wire with recipient:=3}})=false ∧
    check (withSecond {second with wire:={second.wire with debt:=18}})=false ∧
    check (withSecond {second with wire:={second.wire with way:=.refund}})=false ∧
    check (withSecond {second with wire:={second.wire with source:=10}})=false ∧
    check (withSecond {second with wire:={second.wire with amount:=0}})=false ∧
    check (withSecond {second with wire:={second.wire with id:=40}})=false ∧
    checked (splitFile employee)=false ∧
    check (withSecond {second with authority:=none})=false ∧
    check (withSecond {second with authority:=first.authority})=false := by
  decide

def later : More where
  events := [row 99 .opened]
  documents := [⟨130,⟨20,1,85,4,2,1⟩⟩]
  payouts := [restore 90 101]
  mail := [Inbox.Only.Cases.slow 83 84]
  money := ⟨[{hundred with available:=⟨1,81⟩}],
    [{mandate first with issued:=⟨1,82⟩}],[{drain 1 with time:=⟨1,86⟩}],[pay 87 101]⟩

theorem tooLate : review (extend (file) later)=review (file) := by
  apply future
  simp [Future,Later,later,file,atEvent,stampOf,Payment.time,pay,wire,DerivedReturn.Payout.event,
    Inbox.Only.Cases.slow,restore,row,Moment.before_iff]



theorem reachable (i : Dossier) (xs : List (EventId × Option Title))
    (e : readTitles i=some [xs]) :
    ∃ u t, SameCase (snapshot i) u t ∧ (describe (snapshot i) t).titles=xs := by
  unfold readTitles at e
  cases a : (review i).attributed with
  | none => simp [a] at e
  | some r =>
    cases r with
    | error => simp [a,Except.toOption] at e
    | ok pair =>
      obtain ⟨u,z⟩ := pair
      cases z with
      | error => simp [a,Except.toOption] at e
      | ok vs =>
        have q : vs.map Version.titles=[xs] := by simpa [a,Except.toOption] using e
        have m : xs ∈ vs.map Version.titles := by rw [q];exact .head _
        obtain ⟨y,j,k⟩ := List.mem_map.mp m
        obtain ⟨v,g⟩ := (public_iff i u y).mp ⟨vs,a,j⟩
        exact ⟨u,y.hearing,v,(congrArg Version.titles g).symm.trans k⟩

theorem witness : ∃ u t, SameCase (snapshot (file)) u t ∧
    (describe (snapshot (file)) t).titles=[(20,howMuch 100 100)] :=
  reachable _ _ (congrArg Prod.snd sameCash.2.2.2.2.2.2.2.1)
def incomplete : Dossier := {file with prior:=at50,book:=⟨[],[],[],[]⟩}
def only (n : Nat) : Book :=
  ⟨[{hundred with amount:=101}],[mandate (pay 40 n)],[],[pay 40 n]⟩

theorem single :
    glance (file (only 100))=([⟨20,100,some 100⟩],result (howMuch 100 100)) ∧
    glance (file (only 101))=([⟨20,101,none⟩],none) := by
  exact ⟨rfl,rfl⟩

theorem hiddenOrReordered :
    glance incomplete=([⟨20,0,none⟩],none) ∧
    glance (file {employee with rows:=[second,first]})=([⟨20,100,none⟩],none) ∧
    (review (file {employee with papers:=[]})).entries.map Detail.assessment=[none,none] ∧
    (review (file bothBooks)).entries.map Detail.assessment=[some (.employee,40),some (.gift,0)] ∧
    (review (file personalBook)).entries.map Detail.assessment=[some (.own,40),some (.own,60)] ∧
    (review (file)).entries.map Detail.assessment=[some (.employee,40),some (.employee,60)] := by
  repeat' first | apply And.intro | rfl


theorem notInBankStatement :
    ¬ ∃ f : Integrated.Request → Option Nat, ∀ i : Dossier,
       Documented (snapshot i) →
       f (review i).factual=(position (snapshot i) 20).charged := by
  rintro ⟨f,h⟩
  have a : f (review (file)).factual=some 100 :=
    h (file) ((documented_iff _).mp rfl)
  have b : f (review (file)).factual=some 0 :=
    h (file giftBook) ((documented_iff _).mp rfl)
  exact (by decide : (some 100 : Option Nat)≠some 0) (a.symm.trans b)



theorem noHearing :
    glance {file with packet:={Inbox.Only.Cases.late with mail:=[Inbox.Only.Cases.slow 12 13]}}=
      ([⟨20,100,some 100⟩],some []) := by rfl

theorem twoWitnesses : ∃ u t, SameCase (snapshot (splitFile)) u t ∧
    (describe (snapshot (splitFile)) t).titles=[(20,howMuch 40 40),(22,howMuch 60 60)] :=
  reachable _ _ (congrArg Prod.snd boundaries.2.2.2.2.2.2.1)

theorem partialWitness : ∃ u t, SameCase (snapshot (file employee 40)) u t ∧
    (describe (snapshot (file employee 40)) t).titles=[(20,some ⟨2,1,none⟩)] :=
  reachable _ _ (congrArg Prod.snd fiveReadings.2.2.1)
end Dogma.Repeat.ReimbursementCost.Tests
