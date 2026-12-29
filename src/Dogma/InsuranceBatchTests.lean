import Dogma.InsuranceBatchJoint
set_option autoImplicit false
namespace Dogma.Cession.Policy.Insurance.Batch.Tests
open Dogma.One.Injury.Title



def born : Moment := ⟨1,1⟩
def day : Moment := ⟨2,1⟩
def stamp : Moment := ⟨2,2⟩
def cut : Moment := ⟨9,2⟩
def last : Moment := ⟨10,1⟩
def terms : Replacement.Attributes := ⟨⟨15,2⟩,some 91,some 92⟩
def right : Bond := ⟨57,71,57,.injury,11,22,.doAct,.money 4,97⟩
def duty : Bond := ⟨58,72,80,.statute,33,22,.doAct,.money 4,111⟩

def tx (id n : Nat) (atDate knownAt : Moment) : Tranche :=
  ⟨id,57,⟨id+100,72,atDate,⟨58,33,22,.money 4,n⟩⟩,knownAt⟩

def a := tx 101 31 day stamp
def b := tx 102 43 day last
def c := tx 103 37 ⟨9,1⟩ cut
def middle := tx 102 43 ⟨5,1⟩ last
def orderedPair := [a,tx 102 43 stamp last]
def batch := [a,b]
def gap := [a,middle,c]
def waiting := [a,middle,{c with known:=last}]

def dossier (xs : List Tranche) : Dossier :=
  ⟨⟨57,71,born,⟨.property 70,22,11,true,true,true⟩⟩,⟨.property 70,22,born⟩,
   .property 70,⟨57,71,⟨1,2⟩,11,22,.property 70,97,4,terms⟩,duty,57,.yes,
   ⟨57,born,right,duty,.yes⟩,xs⟩
def cert : Certificate := ⟨57,.property 70,duty,.yes⟩
def d := Damage.documents (dossier batch) cert
def f := exposure (dossier batch) right
def old (xs : List Tranche) (u : Moment) := Insurance.review d f xs u
def amounts (v : Review) :=
  v.accounts.map fun p => (Liability.total p.conditional,Liability.total p.confirmed)
def totals (rs : List Batch.Result) :=
  rs.map fun r => (r.actual.credited,r.supported.credited)
def run (xs : List Tranche) (u t : Moment) := answers d f xs u t

def expected (n : Nat) : Batch.Result :=
  ⟨true,true,74,n,⟨74,23,0⟩,⟨n,97-n,0⟩,⟨{right with units:=23},.ordinary,terms⟩,
    ⟨{right with units:=74,creditor:=33},.ordinary,terms⟩⟩

theorem oneHistory :
    (old batch stamp).receipts=[a.receipt,b.receipt] ∧
    (old batch stamp).datedPrefix=[a.receipt] ∧
    (old [b,a] stamp).datedPrefix=[] ∧
    (old batch last).datedPrefix=[a.receipt,b.receipt] ∧
    (old batch last).state=.different ∧ (old batch last).accounts=[] ∧
    (old [b,a] last).accounts=[] ∧
    (Damage.report (dossier batch) cert last).answer=.allocation right (old batch last) ∧
    totals (run batch ⟨2,0⟩ last)=[(0,0)] ∧
    run batch day day=[expected 0] ∧ run batch day stamp=[expected 31] ∧
    run batch day last=[expected 74] ∧ run batch last last=[expected 74] ∧
    fromDamage (dossier batch) cert day stamp=[expected 31] ∧
    fromDamage (dossier batch) cert last last=[expected 74] ∧
    run batch last stamp=[] := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Allowed d f batch day stamp (expected 31) ∧
    (expected 31).insurer.b.answer=⟨33,11,.doAct,.money 4,74⟩ ∧
    (expected 31).original.b.answer=⟨22,11,.doAct,.money 4,23⟩ ∧
    (∀ u t, run batch u t=run [b,a] u t) ∧
    run [b,a] day stamp=[expected 31] ∧
    run [{a with known:=last},{b with known:=stamp}] day stamp=[expected 43] ∧
    proofs [b,a] day stamp=[(101,a.receipt,stamp)] ∧
    proofs batch day last=[(101,a.receipt,stamp),(102,b.receipt,last)] := by
  refine ⟨(answers_iff ..).mp (List.mem_cons_self ..),rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  exact fun u t => (invariant (exchange a b [] rfl) d f u t).1

theorem movedOnce :
    amounts (old [a] last)=[(31,31)] ∧ amounts (old [b] last)=[(43,43)] ∧
    amounts (old orderedPair stamp)=[(74,31)] ∧
    amounts (old orderedPair last)=[(74,74)] ∧
    run orderedPair stamp stamp=[expected 31] ∧ run orderedPair last last=[expected 74] ∧
    totals (run orderedPair day last)=[(31,31)] ∧
    run [tx 102 43 stamp last,a] last last=[] ∧
    (old [b,a] last).state=.different := by
  repeat' first | apply And.intro | rfl

theorem behindGap :
    old gap cut=old waiting cut ∧
    Damage.report (dossier gap) cert cut=Damage.report (dossier waiting) cert cut ∧
    amounts (old gap cut)=[(97,31)] ∧ amounts (old gap last)=[(97,97)] ∧
    (old gap last).accounts.map (fun p => p.confirmed.map fun r =>
      (Liability.moved r,r.transfer.map (·.atDate)))=
      [[(31,some day),(43,some ⟨5,1⟩),(23,some ⟨9,1⟩)]] ∧
    proofs gap cut cut=[(101,a.receipt,stamp),(103,c.receipt,cut)] ∧
    proofs waiting cut cut=[(101,a.receipt,stamp)] ∧
    totals (run gap cut cut)=[(97,68)] ∧ totals (run waiting cut cut)=[(97,31)] ∧
    totals (fromDamage (dossier gap) cert cut cut)=[(97,68)] ∧
    totals (fromDamage (dossier waiting) cert cut cut)=[(97,31)] ∧
    totals (run gap cut last)=[(97,97)] ∧ totals (run [a,c] cut cut)=[(68,68)] ∧
    totals (run gap day last)=[(31,31)] ∧ totals (run gap ⟨5,1⟩ last)=[(74,74)] := by
  repeat' first | apply And.intro | rfl


def renumber (p : Bond) (x : Tranche) : Tranche :=
  {x with receipt:={x.receipt with deal:=p.deal,what:={x.receipt.what with forKey:=p.key}}}
def renumbered (p : Bond) (xs : List Tranche) :=
  let i := dossier xs
  {i with disbursements:=xs.map (renumber p),contract:=p,proof:={i.proof with coveredBy:=p}}
def numbers (p : Bond) (xs : List Tranche) :=
  fromDamage (renumbered p xs) {cert with duty:=p} last last
def same := {duty with deal:=71,source:=57}
theorem numbersMatter :
    numbers duty batch=[expected 74] ∧ numbers same batch=[expected 74] ∧
    numbers {duty with deal:=71} batch=[expected 74] ∧
    numbers {duty with source:=57} batch=[expected 74] ∧
    numbers {same with key:=57} batch=[] ∧
    numbers {same with basis:=.agreement} batch=[expected 74] ∧
    fromDamage (renumbered same batch) cert last last=[] ∧
    amounts (old orderedPair last)=[(74,74)] ∧
    (Damage.report (renumbered same orderedPair) {cert with duty:=same} last).answer=
      .allocation right (Insurance.review (Damage.documents (renumbered same orderedPair)
        {cert with duty:=same}) (exposure (renumbered same orderedPair) right)
        (orderedPair.map (renumber same)) last) ∧
    amounts (Insurance.review (Damage.documents (renumbered same orderedPair)
      {cert with duty:=same}) (exposure (renumbered same orderedPair) right)
      (orderedPair.map (renumber same)) last)=[(74,74)] := by
  repeat' first | apply And.intro | rfl

def pair (n : Nat) := [a,tx 102 n day last]
def view (xs : List Tranche) := (run xs day last).map fun r =>
  (r.received,r.insurer.b.units,r.original.b.units,r.actual.extra)

theorem thresholds :
    view (pair 65)=[(96,96,1,0)] ∧ view (pair 66)=[(97,97,0,0)] ∧
    view (pair 67)=[(98,97,0,1)] ∧ view (pair 80)=[(111,97,0,14)] ∧
    view (pair 81)=[] ∧
    run (pair 81) day day=[] ∧
    totals (run (pair 67) day stamp)=[(97,31)] ∧
    (Liability.ledger f true 97 (pair 67)).map Liability.moved=[31,66] ∧
    (Liability.ledger f true 97 [tx 102 67 day last,a]).map Liability.moved=[67,30] ∧
    view [tx 102 67 day last,a]=[(98,97,0,1)] ∧
    (∀ i, (∃ j, i≤31 ∧ j≤67 ∧ i+j=min 97 (31+67)) ↔ 30≤i ∧ i≤31) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i => range_iff 97 31 67 i⟩



theorem falsification :
    view [a,a]=[] ∧ view [a,{b with uid:=101}]=[] ∧
    view [a,{b with receipt:={b.receipt with uid:=201}}]=[] ∧
    view [a,{b with uid:=201}]=[] ∧ view [{a with uid:=201}]=[] ∧
    view [a,{b with receipt:={b.receipt with uid:=101}}]=[] ∧
    view [a,{b with known:=⟨2,0⟩}]=[] ∧
    view [a,tx 102 0 day last]=[] ∧ view [a,{b with event:=58}]=[] ∧
    view [a,{b with receipt:={b.receipt with what:={b.receipt.what with forKey:=57}}}]=[] ∧
    view [a,{b with receipt:={b.receipt with what:={b.receipt.what with recipient:=23}}}]=[] ∧
    view [a,{b with receipt:={b.receipt with what:={b.receipt.what with object:=.money 5}}}]=[] ∧
    fromDamage (dossier batch) {cert with subject:=.property 79} day last=[] ∧
    view [a,tx 102 31 day stamp]=[(62,62,35,0)] ∧
    view [a,b,tx 104 7 ⟨2,2⟩ last]=[(74,74,23,0)] := by
  repeat' first | apply And.intro | rfl

def unclear := {d with proof:={d.proof with responsible:=.unknown}}
def openCover := {f with applicable:=.unknown}
def srcA : Source := ⟨unclear,.yes⟩
def srcB : Source := ⟨d,.unknown⟩
def combine (ss : List Source) := joint unclear openCover batch ss day stamp

theorem sources :
    totals (combine [])=[(0,0),(0,0),(0,0),(74,31)] ∧
    totals (combine [srcA])=[(0,0),(74,31)] ∧
    combine [srcA,srcB]=[expected 31] ∧
    combine [srcB,srcA,srcB]=[expected 31] ∧
    combine [srcA,srcB,⟨d,.no⟩]=[] ∧
    combine [srcA,⟨{d with subject:=.property 79,cert:={cert with subject:=.property 79}},.yes⟩]=[] ∧
    totals (answers d {f with applicable:=.no} batch day stamp)=[(0,0)] ∧
    answers d {f with applicable:=.conflict} batch day stamp=[] ∧
    answers {d with cert:={cert with insurance:=.unknown}} f batch day stamp=[] := by
  repeat' first | apply And.intro | rfl

def h1 : Batch.History := ⟨unclear,openCover,batch,[srcA,srcB]⟩
def h2 : Batch.History := ⟨d,f,[{a with known:=last},{b with known:=stamp}],[]⟩
def h3 : Batch.History := ⟨d,f,[a],[]⟩
def got74 (r : Batch.Result) := r.insurer.b.units==74
def proof31 (r : Batch.Result) := r.proved==31

theorem alternatives :
    casesOf [h1,h2] day stamp=[expected 31,expected 43] ∧
    Evidence.conclude (casesOf [h1,h2] day stamp) got74=.yes ∧
    Evidence.conclude (casesOf [h1,h2] day stamp) proof31=.unknown ∧
    Evidence.conclude (casesOf [h1,h3] day stamp) got74=.unknown ∧
    Evidence.conclude (casesOf [] day stamp) got74=.conflict ∧
    (∀ r∈combine [], (r.actual.credited=0 ∧ r.supported.credited=0) ∨
      (r.actual.credited=74 ∧ r.supported.credited=31)) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro r h
  have m := List.mem_filter.mp h
  obtain ⟨_,_,_,_,z⟩ := (member ..).mp m.1
  rw [←z]
  cases r.covered <;> cases r.responsible <;>
    first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

def tort (n : Nat) (date : Moment) : Item Delivery :=
  ⟨901,71,date,⟨57,11,22,.money 4,n⟩⟩
def net (e : Item Delivery) :=
  (withDirect d f batch e day stamp).map fun s =>
    (s.insurer.b.units,s.original.b.units,s.supported.credited,s.actual.extra)

theorem collision :
    right.direct (tort 30 ⟨1,3⟩)=true ∧ duty.direct (tort 30 ⟨1,3⟩)=false ∧
    right.direct a.receipt=false ∧ duty.direct a.receipt=true ∧
    net (tort 30 ⟨1,3⟩)=[(67,0,31,7)] ∧ net (tort 97 ⟨1,3⟩)=[(0,0,0,74)] ∧
    net (tort 22 day)=[(74,1,31,0)] ∧ net (tort 23 day)=[(74,0,31,0)] ∧
    net (tort 24 day)=[] ∧ net (tort 24 ⟨1,3⟩)=[(73,0,31,1)] ∧
    net {tort 23 day with uid:=101}=[] ∧ net {tort 23 day with uid:=202}=[] ∧
    net a.receipt=[] ∧ net (tort 20 stamp)=[] ∧
    view [a,{b with receipt:=tort 23 day}]=[] ∧
    balance right day [a.receipt,b.receipt,tort 23 day]=⟨23,74,0⟩ ∧
    balance duty day [a.receipt,b.receipt,tort 23 day]=⟨74,37,0⟩ := by
  repeat' first | apply And.intro | rfl



def during (n : Nat) (date : Moment) :=
  totals (withDirect d f gap (tort n date) cut cut)
theorem intervening :
    during 24 ⟨5,0⟩=[(73,68)] ∧ during 24 ⟨5,1⟩=[] ∧
    during 24 ⟨5,2⟩=[] ∧ during 23 ⟨5,2⟩=[(74,68)] ∧
    totals (withDirect d f batch (tort 23 ⟨3,1⟩) cut cut)=[(74,31)] ∧
    totals (withDirect d f batch (tort 24 ⟨3,1⟩) cut cut)=[] ∧
    totals (withDirect d f batch (tort 24 ⟨3,1⟩) cut last)=[] := by
  repeat' first | apply And.intro | rfl

def full := tx 101 97 day stamp
def pending := tx 102 5 ⟨5,1⟩ last
def small := tx 103 1 ⟨9,1⟩ cut
def early := [full,pending,small]
def late := [full,pending,{small with known:=last}]

theorem hiddenByCap :
    amounts (old early cut)=[(97,97)] ∧ old early cut=old late cut ∧
    totals (run early cut cut)=[(97,97)] ∧ totals (run late cut cut)=[(97,97)] ∧
    (run early cut cut).map Batch.Result.proved=[98] ∧
    (run late cut cut).map Batch.Result.proved=[97] ∧
    proofs early cut cut=[(101,full.receipt,stamp),(103,small.receipt,cut)] ∧
    proofs late cut cut=[(101,full.receipt,stamp)] := by
  repeat' first | apply And.intro | rfl

theorem lateChange :
    Cession.change (reduced f 66) (eventAt f b 66) stamp true=none ∧
    Cession.change (reduced f 66) (eventAt f b 66) last true=
      some ⟨(expected 31).original,⟨{right with creditor:=33,units:=43},.ordinary,terms⟩,102,day⟩ ∧
    (eventAt f b 66).known=some last ∧
    run batch day stamp=[expected 31] ∧ run batch day last=[expected 74] ∧
    (old batch last).accounts=[] := by
  repeat' first | apply And.intro | rfl

def health : Dossier :=
  let i := dossier batch
  {i with
    interest:=.bodily 70
    event:={i.event with what:={i.event.what with interest:=.personal 70}}
    holder:={i.holder with interest:=.personal 70}
    assessment:={i.assessment with interest:=.personal 70}}
def bodily := {cert with subject:=.bodily 70}

theorem retained :
    (Damage.report health bodily day).payments=[a.receipt,b.receipt] ∧
    (Damage.report health bodily day).answer=.retained right ∧
    fromDamage health bodily day last=[] ∧ fromDamage (dossier batch) cert day last=[expected 74] := by
  repeat' first | apply And.intro | rfl

theorem missingAction :
    let worlds : List Batch.History := [⟨d,f,gap,[]⟩,⟨d,f,[a,c],[]⟩]
    totals (casesOf worlds cut cut)=[(97,68),(68,68)] ∧
    Evidence.conclude (casesOf worlds cut cut) (fun r => r.insurer.b.units==97)=.unknown ∧
    Evidence.conclude (casesOf worlds cut cut) (fun r => decide (68≤r.insurer.b.units))=.yes := by
  exact ⟨rfl,rfl,rfl⟩

theorem severalFiles :
    let other : Batch.History := ⟨d,f,[b,a],[]⟩
    Evidence.conclude (casesOf [h1,other] day stamp) (fun r => r==expected 31)=.yes ∧
    Evidence.conclude (casesOf [h1,h2] day stamp) (fun r => r==expected 31)=.unknown ∧
    Evidence.conclude (casesOf [h1,h2] day last) (fun r => r==expected 74)=.yes := by
  exact ⟨rfl,rfl,rfl⟩

end Dogma.Cession.Policy.Insurance.Batch.Tests
