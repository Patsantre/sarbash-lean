import Dogma.AgreementCapForms
import Dogma.CeilingChoiceTests




set_option autoImplicit false
namespace Dogma.Redress.Cap.Agreement.Tests
open Intent.Tests (simple known)
open Cap.Trials (law entry)

def empty : Register := ⟨some [],[]⟩
def plain := {simple with terms:={simple.terms with cap:=60,intent:=false}}
def buyer := {plain with terms:={plain.terms with consumer:=true}}
def joined := {plain with terms:={plain.terms with adhesion:=true}}
def review (x : Intent.File) (r := Reach.author) (f := empty) (v := Intent.Severance.part) :=
  evaluate x f r v .proofRisk
def line (n : Nat) (hit := false) (ok := true) (lawful := 80) (external := false)
    (ids : List Key := []) : Answer :=
  ⟨⟨.absence,false,hit,false,n⟩,lawful,ok,external,ids⟩
def permitted := line 60
def barredTerm := line 80 true false
def price (x : Intent.File) (n : Nat) := {x with terms:={x.terms with cap:=n}}
def atTime (x : Intent.File) (p : Nat) := {x with terms:={x.terms with signed:=⟨4,p⟩}}
def scope (x : Intent.File) (s : Scope) := {x with statute:=some {law 80 with area:=s}}

theorem D2320 :
    review plain=[permitted] ∧ review (price plain 79)=[line 79] ∧
    review (price plain 80)=[line 80] ∧ review (price plain 81)=[line 80] ∧
    review {plain with terms:={plain.terms with otherBar:=true}}=[line 80 false false 80 true] ∧
    review {plain with terms:={plain.terms with debt:=6}}=[] ∧
    review {plain with loss:={plain.loss with units:=99}}=[] ∧
    review {plain with docket:={plain.docket with currency:=2}}=[] ∧
    review {plain with cut:=⟨4,1⟩}=[] := by
  repeat' first | apply And.intro | rfl

theorem D2325 :
    review joined=[barredTerm] ∧ review buyer=[barredTerm] ∧
    review joined .common=[permitted] ∧ review buyer .common=[barredTerm] ∧
    review {joined with statute:=none}=[line 60 false true 100] ∧
    review (scope joined (.activity 1))=[permitted] ∧
    review (scope buyer (.activity 1))=[permitted] ∧
    review (scope buyer (.breach 17 .missing))=[barredTerm] ∧
    review (scope buyer (.breach 17 .defective))=[line 60 false true 100] ∧
    review (scope buyer (.breach 18 .missing))=[line 60 false true 100] ∧
    review {buyer with statute:=some {law 80 with item:=.penalty}}=[line 60 false true 100] := by
  repeat' first | apply And.intro | rfl

def deliberate := {known with terms:={joined.terms with intent:=true}}
def noEvent := {entry with incident:={entry.incident with kind:=.none}}
theorem D2328 :
    void400 .author noEvent joined.statute joined.terms=false ∧
    review (price joined 79)=[barredTerm] ∧ review (price joined 80)=[line 80] ∧
    review (atTime joined 1)=[barredTerm] ∧ review (atTime joined 3)=[permitted] ∧
    void400 .author entry joined.statute (atTime joined 2).terms=false ∧
    review (atTime joined 2)=[] ∧
    review deliberate=[⟨⟨.intent,true,true,true,80⟩,80,false,false,[]⟩] ∧
    review {joined with terms:={joined.terms with beneficiary:=9}}=[] := by
  repeat' first | apply And.intro | rfl


theorem oneChange :
    (review plain).map (fun a => (a.reaction,a.saving))=[(.outside,20)] ∧
    (review buyer).map (fun a => (a.reaction,a.saving))=[(.void,0)] ∧
    (review (scope buyer (.activity 1))).map (fun a => (a.reaction,a.saving))=[(.outside,20)] ∧
    (review (scope buyer (.breach 17 .missing))).map (fun a => (a.reaction,a.saving))=[(.void,0)] := by
  repeat' first | apply And.intro | rfl

def small (x : Intent.File) :=
  {x with entry:={x.entry with profit:=0},loss:={x.loss with units:=40}}
def broad := {plain with terms:={plain.terms with intent:=true}}
theorem coincident :
    review (small plain)=[line 40 false true 40] ∧
    review (small buyer)=[line 40 true false 40] ∧
    review {buyer with statute:=some {law 80 with upper:=none}}=[line 60 false true 100] ∧
    review {buyer with statute:=some {law 80 with upper:=none,actualOnly:=true}}=
      [line 40 true false 40] ∧
    review broad=[⟨⟨.absence,false,false,true,60⟩,80,true,false,[]⟩] ∧
    review broad .author empty .whole=[⟨⟨.absence,false,false,true,80⟩,80,false,false,[]⟩] ∧
    review {plain with entry:={entry with incident:={entry.incident with event:=⟨4,1⟩}}}=[] ∧
    review {plain with terms:={plain.terms with deal:=9}}=[] ∧
    review {plain with terms:={plain.terms with byParty:=2}}=[] := by
  repeat' first | apply And.intro | rfl

def special : Minimum := ⟨11,entry.incident,.damages,true,true,80⟩
def wrongEvent := {special with id:=12,episode:={entry.incident with event:=⟨4,1⟩}}
def percent := {special with id:=13,head:=.separate .interest}
def second := {special with id:=14,threshold:=61}
def catalogue : Register := ⟨some [14,13,12,11],[wrongEvent,percent,special,second]⟩
def sector := scope buyer (.activity 1)
def industry := scope plain (.activity 1)
theorem exceptions :
    review sector=[permitted] ∧ review industry .author catalogue=[permitted] ∧
    review sector .author catalogue=[line 80 false false 80 false [11,14]] ∧
    review sector .common catalogue=[line 80 false false 80 false [11,14]] ∧
    review buyer .author catalogue=[line 80 true false 80 false [11,14]] ∧
    review (atTime sector 3) .author catalogue=[permitted] ∧
    review (price sector 61) .author catalogue=[line 80 false false 80 false [11]] ∧
    review sector .author ⟨some [12,13],[percent,wrongEvent]⟩=[permitted] ∧
    review sector .author ⟨none,[]⟩=[] ∧
    review sector .author ⟨some [11],[]⟩=[] ∧
    review sector .author ⟨some [],[special]⟩=[] ∧
    review sector .author ⟨some [11],[special,special]⟩=[] ∧
    review sector .author ⟨some [11,11],[special]⟩=[] := by
  repeat' first | apply And.intro | rfl

def interest : OtherTerm := ⟨.interest,60,some (.kind 17,80),false,false⟩
def side (x : Intent.File) (a : OtherTerm) (f := empty) :=
  compareForms x f .author .part .proofRisk a
theorem forms :
    side sector interest=[(permitted,⟨.interest,.void,false,false,[],false⟩)] ∧
    side buyer {interest with fixed:=some (.activity 1,80)}=
      [(barredTerm,⟨.interest,.outside,false,false,[],true⟩)] ∧
    side buyer {interest with proposed:=80} catalogue=
      [(line 80 true false 80 false [11,14],⟨.interest,.outside,false,false,[],true⟩)] ∧
    side buyer {interest with fixed:=none} catalogue=
      [(line 80 true false 80 false [11,14],⟨.interest,.outside,false,false,[13],false⟩)] ∧
    side buyer {interest with head:=.named 90,fixed:=none} catalogue=
      [(line 80 true false 80 false [11,14],⟨.named 90,.outside,false,false,[],true⟩)] := by
  repeat' first | apply And.intro | rfl

open Forfeit.Writing (Offer Reading)
open Forfeit.Law (Statute Ruling)
def fine (n : Nat) : Obligations.Penalty.Tariff := ⟨n,0,none⟩
def minimum : Statute := ⟨entry.incident.debt,.missing,fine 80,.yes⟩
def written : Offer :=
  ⟨⟨2,true⟩,⟨3,true⟩,[(entry.incident.debt,.missing)],.signed,.signed,false,fine 60,true⟩
def compareFine (x : Intent.File) (a := written) (w := Reading.author) :=
  rates x empty .author .part .proofRisk minimum a false w
def atLaw := Forfeit.Law.floor (fine 80)
theorem penalty :
    compareFine plain=[(permitted.finding,atLaw)] ∧
    compareFine buyer=[(barredTerm.finding,atLaw)] ∧
    compareFine plain written .citation=[(permitted.finding,.reductionOpen)] ∧
    compareFine plain {written with tariff:=fine 90}=
      [(permitted.finding,Forfeit.Law.higher (fine 90))] ∧
    compareFine plain {written with form:=.oral}=[] ∧
    compareFine plain {written with creditor:=⟨4,true⟩}=[] ∧
    compareFine plain {written with subject:=[(entry.incident.debt,.quality)]}=[] ∧
    compareFine plain {written with subject:=[(entry.incident.debt,.any)]}=
      [(permitted.finding,atLaw)] := by
  repeat' first | apply And.intro | rfl



def collision : Offer :=
  {written with subject:=({entry.incident.debt with units:=2},.missing)::written.subject}

theorem attack :
    Terms.pairs plain .author .part .proofRisk minimum collision false .author=
      [(permitted.finding,atLaw)] ∧
    compareFine plain collision=[] ∧
    compareFine plain {collision with subject:=collision.subject.reverse}=[] ∧
    compareFine plain {written with subject:=written.subject ++ written.subject}=
      [(permitted.finding,atLaw)] ∧
    compareFine plain {written with main:=.oral}=[] ∧
    review plain=[permitted] := by
  repeat' first | apply And.intro | rfl


theorem counterexamples :
    (¬∀ x, base x=80 → x.terms.cap=60 → ∀ o ∈ review x, o.finding.amount=60) ∧
    (¬∀ x, x.terms.consumer=true → base x=80 → ∀ o ∈ review x, o.reaction=.void) ∧
    (¬∀ x y, ∀ a ∈ review x, ∀ b ∈ review y,
      a.finding.amount=b.finding.amount → a.reaction=b.reaction) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have fail := h buyer rfl rfl barredTerm (List.mem_cons_self ..)
    cases fail
  · have fail := h sector rfl rfl permitted (List.mem_cons_self ..)
    cases fail
  · have fail := h (small plain) (small buyer)
      (line 40 false true 40) (List.mem_cons_self ..)
      (line 40 true false 40) (List.mem_cons_self ..) rfl
    cases fail
end Dogma.Redress.Cap.Agreement.Tests
