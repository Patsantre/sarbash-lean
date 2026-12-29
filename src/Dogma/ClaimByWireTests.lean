import Dogma.ClaimByWireMinimum
import Dogma.InsurerAgentTests

set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Cession.Policy.ClaimByWire.Tests
open Dogma.One.Injury.Title
open Insurance Insurance.Batch Insurance.Batch.Payee
open Insurance.Batch.Payee.Agent.Cases
open Insurance.Batch.Payee.Examples (otherCert)

def day5 : Moment := ⟨5,1⟩
def day6 : Moment := ⟨6,1⟩
def day8 : Moment := ⟨8,1⟩
def d31 := {a with known:=shownAt}
def y43 := entry 350 43 day5 day6 29
def note6 := fact y43 .yes day6
def note8 := fact y43 .yes day8
def open8 := fact y43 .unknown day8
def deny8 := fact y43 .no day8
def policy := {base.contract with units:=120}
def agreement := {base.proof.against with basis:=.agreement,source:=91,units:=100}
def holder (start : Moment) : Recipient.File :=
  ⟨policy,[⟨29,26,63,82,.period start day6⟩],[],false⟩

def q91 : Input :=
  ⟨{base with
        contract:=policy,assessment:={base.assessment with amount:=100},
        proof:={base.proof with against:=agreement,coveredBy:=policy},
        disbursements:=[d31,y43]},
    .contract 91 62,{otherCert with duty:=policy},holder day5,[note6,note8],day5,day8⟩

def history (q : Input) (xs : List Tranche) :=
  {q with file:={q.file with disbursements:=xs}}

def summary (q : Input) := figures (read q).results
def outcome (q : Input) := ((read q).floorByDirect,summary q)

def all74 : Batch.Result :=
  ⟨true,true,74,74,⟨74,26,0⟩,⟨74,26,0⟩,
   ⟨⟨62,81,91,.agreement,14,26,.doAct,.money 7,26⟩,.ordinary,⟨⟨13,4⟩,some 3,some 8⟩⟩,
   ⟨⟨62,81,91,.agreement,14,38,.doAct,.money 7,74⟩,.ordinary,⟨⟨13,4⟩,some 3,some 8⟩⟩⟩



theorem replay91 :
    let old := Agent.Confirmations.read q91.file q91.cert q91.authority q91.notes q91.cut q91.asOf
    old.admitted=true ∧ old.values=[] ∧
    Batch.answers (documents q91) (claim q91) q91.file.disbursements day5 day8=[] ∧
    Batch.answers (documents q91) (claim q91) (wires q91) day5 day8=[all74] ∧
    (read q91).payments=[d31,y43] ∧ (read q91).indirect=[(y43,.confirmed)] ∧
    (read q91).results=[all74] ∧ (read q91).floorByDirect=some 31 ∧
    values {q91 with notes:=[note8,note6,note8]}=[all74] := by
  repeat' first | apply And.intro | rfl

theorem unique91 (r) : Entitled q91 r ↔ r=all74 := by
  have w : values q91=[all74] := rfl
  rw [←values_iff,w]
  simp


theorem oneFact :
    outcome {q91 with title:=.contract 92 62}=(none,[]) ∧
    outcome {q91 with title:=.contract 91 61}=(none,[]) ∧
    outcome {q91 with authority:=holder day6}=(none,[]) ∧
    outcome {q91 with cert:={q91.cert with subject:=.property 77}}=(none,[]) ∧
    outcome {q91 with notes:=[note6,{note8 with beneficiary:=29}]}=(none,[]) ∧
    outcome {q91 with notes:=[note6,deny8]}=(none,[]) ∧
    outcome {q91 with asOf:=⟨5,0⟩}=(none,[]) := by
  repeat' first | apply And.intro | rfl

def noDelict := {q91 with file:={q91.file with
    event:={q91.file.event with what:={q91.file.event.what with wrongful:=false}}}}
theorem independent :
    arise noDelict.file.event noDelict.file.holder noDelict.cut=none ∧
    values noDelict=[all74] ∧ values {noDelict with title:=.injury}=[] := by
  exact ⟨rfl,rfl,rfl⟩

def undecided := {q91 with authority:=holder day6,notes:=[open8]}
def negative := {undecided with notes:=[deny8]}

theorem prior31 :
    outcome {q91 with cut:=⟨5,0⟩}=(some 31,[(31,31,31,69,31,0)]) ∧
    outcome {q91 with asOf:=day5}=(some 31,[]) ∧
    outcome {q91 with asOf:=day6}=(some 31,[(74,74,74,26,74,0)]) ∧
    (read undecided).indirect=[(y43,.unknown)] ∧
    outcome undecided=(some 31,[]) ∧ outcome {q91 with notes:=[open8]}=(some 31,[]) ∧
    outcome {q91 with notes:=[note6,open8]}=(some 31,[]) ∧
    outcome negative=(some 31,[(31,31,31,69,31,0)]) ∧
    outcome (history undecided [a,y43])=(some 0,[]) ∧
    Dogma.Received policy day5 [d31.receipt,y43.receipt] 31 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  exact (Dogma.received_iff ..).mp rfl



def resolutions (n : Nat) :=
  ∃ f ns, ∃ r ∈ values {undecided with authority:=f,notes:=ns}, r.insurer.b.units=n

theorem exactAlternatives (n : Nat) : resolutions n ↔ n=31 ∨ n=74 := by
  constructor
  · rintro ⟨f,ns,r,m,rfl⟩
    exact (twoPayments (x:=d31) (y:=y43) m rfl rfl rfl rfl).2
  · rintro (rfl | rfl)
    · exact ⟨holder day6,[deny8],_,List.Mem.head _,rfl⟩
    · exact ⟨holder day5,[note6,note8],_,List.Mem.head _,rfl⟩

theorem fixedAuthority (ns : List Finding) (r : Batch.Result) :
    (r ∈ values {undecided with notes:=ns} → r.insurer.b.units=31) ∧
    (r ∈ values {q91 with notes:=ns} → r.insurer.b.units=74) := by
  constructor <;> intro m <;> exact (twoPayments (x:=d31) (y:=y43) m rfl rfl rfl rfl).1

theorem sharp (n : Nat) : (∀ m, resolutions m → n ≤ m) ↔ n ≤ 31 := by
  constructor
  · exact fun h => h 31 ((exactAlternatives ..).mpr (.inl rfl))
  · intro b m e
    rw [exactAlternatives] at e
    omega


theorem notFinal :
    directFloor {q91 with asOf:=day5}=some 31 ∧
    values {q91 with asOf:=day5}=[] ∧
    all74 ∈ values q91 ∧ 31 < all74.insurer.b.units ∧
    31 ≤ all74.supported.credited ∧ all74.supported.credited ≤ all74.insurer.b.units := by
  have m : all74 ∈ values q91 := (values_iff ..).mpr ((unique91 _).mpr rfl)
  have low : directFloor {q91 with asOf:=day5}=some 31 := rfl
  exact ⟨low,rfl,m,by decide,everyResolution low q91.authority q91.notes day8 rfl m⟩

def short : Recipient.File := ⟨base.contract,[⟨29,26,63,82,.period paid shownAt⟩],[],false⟩
def q97 : Input := ⟨file [a,out],.injury,otherCert,short,[Agent.Cases.yes,fact out .yes finalDay],paid,finalDay⟩
def extra (n : Nat) := summary (history q97 [a,out,entry 103 n paid shownAt])

theorem replay3666 :
    (receivedBy short q97.notes).values=[] ∧
    outcome {q97 with asOf:=paid}=(some 0,[]) ∧
    outcome {q97 with asOf:=shownAt}=(some 0,[(74,43,74,23,43,0)]) ∧
    outcome q97=(some 31,[(74,74,74,23,74,0)]) ∧
    values (history q97 [out,a])=values q97 ∧
    outcome {q97 with authority:=revoked}=(none,[]) ∧
    Recipient.routed .author revoked out.receipt [] paid=some ⟨43,68,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    extra 22=[(96,96,96,1,96,0)] ∧ extra 23=[(97,97,97,0,97,0)] ∧
    extra 24=[(98,98,97,0,97,1)] ∧ extra 37=[(111,111,97,0,97,14)] ∧
    extra 38=[] ∧ extra 0=[] := by
  repeat' first | apply And.intro | rfl

def contract97 := {q97 with
  title:=.contract 91 62,
  file:={q97.file with proof:={q97.file.proof with against:={agreement with units:=97}}}}

theorem sameCap :
    summary contract97=[(74,74,74,23,74,0)] ∧
    summary (history contract97 [a,out,entry 103 37 paid shownAt])=[(111,111,97,0,97,14)] ∧
    ∀ xs r, r ∈ values (history contract97 xs) →
      r.insurer.b.units + r.original.b.units = 97 ∧ r.insurer.b.units ≤ 97 := by
  refine ⟨rfl,rfl,fun _ _ m => ?_⟩
  obtain ⟨_,_,_,balance,limit,_⟩ := amounts m
  exact ⟨balance,limit⟩

def resident := {y43 with receipt:={y43.receipt with what:={y43.receipt.what with recipient:=26}}}
def changed := history q91 [d31,resident]



theorem stale :
    Agent.Confirmations.audit changed.file changed.authority changed.notes day5 day8=true ∧
    checkLinks changed=false ∧ outcome changed=(none,[]) ∧
    outcome {changed with notes:=[]}=(some 74,[(74,74,74,26,74,0)]) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def another := entry 351 43 day5 day6 29
def twice := {q91 with notes:=[note6,note8,fact another .yes day8]}
def copied := {another with receipt:=y43.receipt}
def cross := {another with uid:=d31.receipt.uid}

theorem duplicates :
    summary (history q91 [y43])=[(43,43,43,57,43,0)] ∧
    outcome (history q91 [d31,y43,y43])=(none,[]) ∧
    outcome (history undecided [d31,y43,y43])=(none,[]) ∧
    outcome (history negative [d31,y43,y43])=(none,[]) ∧
    outcome (history {q91 with notes:=[note6,fact copied .yes day8]} [d31,y43,copied])=(none,[]) ∧
    outcome (history {undecided with notes:=[]} [d31,cross])=(none,[]) ∧
    outcome (history {undecided with notes:=[]} [d31,{another with uid:=d31.uid}])=(none,[]) ∧
    summary (history twice [y43,another])=[(86,86,86,14,86,0)] ∧
    summary (history twice [another,y43])=[(86,86,86,14,86,0)] ∧
    summary (history twice [d31,y43,another])=[(117,117,100,0,100,17)] := by
  repeat' first | apply And.intro | rfl

def reissue (item : Item Delivery) (agency := Evidence.yes) :=
  let x := {y43 with receipt:=item}
  outcome (history {q91 with notes:=[fact x agency day6,fact x agency day8]} [d31,x])

theorem identity :
    reissue y43.receipt=(some 31,[(74,74,74,26,74,0)]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with recipient:=30}}=(none,[]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with giver:=14}}=(none,[]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with giver:=14}} .unknown=(none,[]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with recipient:=38}} .unknown=(none,[]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with forKey:=62}}=(none,[]) ∧
    reissue {y43.receipt with what:={y43.receipt.what with object:=.money 8}}=(none,[]) ∧
    reissue {y43.receipt with deal:=81}=(none,[]) ∧
    outcome {q91 with notes:=[note6,{note8 with issued:=paid}]}=(none,[]) ∧
    outcome {undecided with notes:=[open8,{open8 with agency:=.conflict}]}=(none,[]) ∧
    outcome (history undecided [y43,d31])=(none,[]) := by
  repeat' first | apply And.intro | rfl

def status (a b : Evidence) :=
  {q91 with file:={q91.file with applicable:=a,proof:={q91.file.proof with responsible:=b}}}

theorem conditions :
    outcome (status .yes .unknown)=(some 0,[(74,74,0,100,0,0),(74,74,74,26,74,0)]) ∧
    outcome (status .unknown .yes)=(some 0,[(74,74,0,100,0,0),(74,74,74,26,74,0)]) ∧
    outcome (status .yes .no)=(some 0,[(74,74,0,100,0,0)]) ∧
    outcome (status .yes .conflict)=(none,[]) ∧
    outcome {status .yes .unknown with notes:=[open8]}=(some 0,[]) := by
  repeat' first | apply And.intro | rfl

def paidBy14 : Item Delivery := ⟨620,81,paid,⟨62,14,26,.money 7,31⟩⟩
theorem different31 :
    policy.direct paidBy14=false ∧ agreement.direct paidBy14=true ∧
    figures (afterDebtor (history q91 [y43]) paidBy14)=[(43,43,43,26,43,0)] ∧
    figures (afterDebtor q91 paidBy14)=[(74,74,69,0,69,5)] ∧
    afterDebtor q91 d31.receipt=[] ∧
    afterDebtor negative {paidBy14 with uid:=y43.receipt.uid}=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Policy.ClaimByWire.Tests
