import Dogma.ExternalThree
import Dogma.GuaranteeRelianceTests
import Dogma.GuaranteeAccordTests



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 7800000
namespace Dogma.Guarantee.ExternalThree.Tests
open Autonomy.Pleas (Plea)
open Call (Request)
open Ledger (money)

def transfer (b : Bond) (n : Nat) : Item Dogma.Delivery :=
  ⟨27,b.deal,⟨8,1⟩,⟨b.key,b.debtor,b.creditor,b.object,n⟩⟩
def fee := Autonomy.Monthly.fee bank.parties 2
def third : Bond := ⟨87,91,87,.agreement,6,4,.doAct,.money 1,30⟩
def fact : Plea := ⟨42,.own,5,.no,false⟩
def normal : World :=
  {principal:=⟨builder,Guarantee.order,[],.yes,.yes,.no,.no,⟨8,2⟩⟩
   performance:=19, invalidity:=21, acceptance:=22
   issueFee:=⟨20,fee,⟨8,2⟩,[transfer fee 10]⟩
   others:=[⟨30,third,⟨8,2⟩,[transfer third 30]⟩]
   statements:=[fact]}
def changed : World :=
  {normal with
    principal:={normal.principal with receipts:=[transfer builder 100],basis:=.no,noObjections:=.yes}
    issueFee:={normal.issueFee with receipts:=[]}
    others:=[⟨30,third,⟨8,2⟩,[]⟩]}



def earlier : Request :=
  {Call.amended with
   requested:=40
   main:={Call.amended.main with demand:=6,sent:=⟨6,1⟩,delivery:=.received ⟨7,1⟩}}
def now : Request := {Call.attach Call.act with requested:=60}
def first := money 50 7 2 6 15
def second := money 51 7 3 6 25
def stamps := [Review.old,{Review.old with demand:=6},{Unified.eight with demand:=6}]
def digest (p : Call.Rule) :=
  Reliance.Trial.make {Reliance.Trial.sent with filing:=p}
def sample (p : Call.Rule) : File :=
  {current:=⟨digest p,100,now,11,stamps,[first,second],⟨11,3⟩,0,none,[]⟩
   currency:=1,cut:=⟨16,4⟩,others:=[earlier]}
def base := sample Call.prescribed
def more := sample {Call.prescribed with required:=[⟨7,some [.original]⟩,⟨8,some [.copy]⟩]}
def signed (i : File) (ks : List Key) (refs : List Deal := [7,8,91]) : Words :=
  let w : Words := ⟨refs,ks,[]⟩
  {w with marks:=[Issuance.sealed (paper i.current w)]}
def terms := signed base [42]
def run (i : File) (w : World) (ks : List Key := [42]) :=
  (report i (signed i ks) w).2
def due (n : Nat) : Bond := ⟨5,5,5,.guarantee,3,1,.doAct,.money 1,n⟩
def owed (n : Nat) : Finding := ⟨some (due n),[],false,false,.pay (due n)⟩

theorem different :
    (report base terms normal).1=(true,true,⟨0,100,0⟩,⟨10,0,0⟩,[⟨30,0,0⟩]) ∧
    (report base terms changed).1=(true,true,⟨100,0,0⟩,⟨0,10,0⟩,[⟨0,30,0⟩]) ∧
    (external base normal).map (·.failure)=[.no,.no,.no,.no,.no] ∧
    (external base changed).map (·.failure)=[.yes,.yes,.yes,.yes,.yes] := by
  repeat' first | apply And.intro | rfl

theorem simultaneous :
    (report base terms normal).2=[owed 60] ∧
    (report base terms changed).2=(report base terms normal).2 := by
  refine ⟨rfl,replace_three base terms changed normal ?_ ?_ rfl⟩
  all_goals
    intro p m
    simp only [external,pleas,World.pleas,changed,normal,List.map,List.cons_append,
      List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h|h|h|h <;> subst p <;> decide

theorem documentary :
    run base changed=[owed 60] ∧
    run more changed=[⟨some (due 60),[.annex],false,false,.refuse⟩] ∧
    run more normal=run more changed ∧
    funds base=funds more ∧
    (report more terms changed).2=[] := by
  repeat' first | apply And.intro | rfl

def unmet (n : Nat) : Finding := ⟨some (due n),[],false,true,.unmet⟩



theorem one_condition :
    run base changed=[owed 60] ∧
    run base changed [42,30]=[unmet 60] ∧
    run base changed [42,19]=[unmet 60] ∧
    run base normal [42,19]=[owed 60] ∧
    run base changed [42,20]=[unmet 60] ∧
    run base changed [42,91]=[owed 60,unmet 60] ∧
    (report base (signed base [42] []) changed).2=[owed 60] := by
  repeat' first | apply And.intro | rfl

def contrary := {changed with statements:=[fact,⟨30,.outside,91,.no,false⟩]}
theorem conflict :
    Autonomy.Pleas.closed (pleas base contrary)=false ∧
    run base contrary=[owed 60] ∧ run base contrary [42,30]=[] ∧
    run base {changed with statements:=[]}=[owed 60,unmet 60] := by
  repeat' first | apply And.intro | rfl



def eighty : File :=
  let dispatch := {Reliance.Trial.sent with text:={bank with quantity:=.fixed 80},filing:=Call.prescribed}
  let x := {base.current with
    copy:=Reliance.Trial.make dispatch
    face:=80
    request:={now with requested:=80}
    paid:=[]}
  ⟨x,1,base.cut,[],none⟩
def thirdPlea : Plea := ⟨30,.outside,91,.yes,false⟩
def reasons3 : List Plea := [⟨19,.main,7,.yes,true⟩,⟨20,.internal,8,.yes,false⟩,thirdPlea]
def check80 (ks : List Key) (xs : List Plea) := evaluate eighty (signed eighty ks) xs
theorem references :
    check80 [] []=[owed 80] ∧ check80 [] reasons3=[owed 80] ∧
    check80 [30] reasons3=[unmet 80] ∧
    check80 [30] (reasons3.take 2)=[owed 80,unmet 80] ∧
    check80 [30] ({thirdPlea with failure:=.no}::reasons3)=[] ∧
    check80 [] ({thirdPlea with failure:=.no}::reasons3)=[owed 80] := by
  repeat' first | apply And.intro | rfl

def withPayment (e : Item Ledger.Payment) : File :=
  {base with current:={base.current with paid:=[first,second,e]}}
def last (n : Nat) := money 52 12 1 8 n
def ceased : Finding := ⟨none,[],false,false,.ceased⟩

theorem boundary :
    run (withPayment (last 59)) changed=[owed 1] ∧
    run (withPayment (last 60)) changed=[ceased] ∧
    run (withPayment (last 60)) normal=[ceased] ∧
    funds (withPayment (last 61))=⟨100,0,1⟩ ∧
    run (withPayment (last 61)) changed=[] ∧
    run (withPayment {last 60 with deal:=91}) changed=[owed 60] ∧
    run (withPayment {last 60 with what:={(last 60).what with guarantor:=2}}) changed=[owed 60] ∧
    run (withPayment {last 60 with what:={(last 60).what with beneficiary:=4}}) changed=[owed 60] ∧
    run (withPayment {last 60 with what:={(last 60).what with received:=false}}) changed=[owed 60] ∧
    run (withPayment {last 60 with time:=⟨16,5⟩}) changed=[owed 60] ∧
    run (withPayment {last 60 with uid:=51}) changed=[] ∧
    run (withPayment (money 52 12 1 77 60)) changed=[] := by
  repeat' first | apply And.intro | rfl

def asking (i : File) (q : Request) :=
  {i with current:={i.current with request:=q}}
def smaller := {now with requested:=35}
def oral := {now with form:=.oral}
def tooLate := {now with main:={now.main with sent:=⟨21,1⟩,delivery:=.received ⟨21,2⟩}}
def late := asking {base with cut:=⟨21,3⟩} tooLate
def ended := {base with agreement:=some End.Accord.Trials.pact}

theorem independent_grounds :
    run (asking base smaller) changed=[⟨some (due 60),[],false,false,.pay (due 35)⟩] ∧
    run (asking (withPayment (last 35)) smaller) changed=
      [⟨some (due 25),[],false,false,.satisfied⟩] ∧
    run (asking base {now with requested:=90}) changed=[owed 60] ∧
    run (asking base oral) changed=[⟨some (due 60),[.request],false,false,.refuse⟩] ∧
    run (asking more oral) changed=[⟨some (due 60),[.request,.annex],false,false,.refuse⟩] ∧
    run late changed=[⟨none,[.late],false,false,.refuse⟩] ∧
    run ended changed=[ceased] ∧ run {base with cut:=⟨21,0⟩} changed=[ceased] ∧
    run {base with current:=Pause.Scrutiny.switch (fun _ => some false) base.current} changed=
      [owed 60] := by
  repeat' first | apply And.intro | rfl

def sign : Pause.Docket.Indication :=
  ⟨5,8,.performance 11 2 1 true,true,⟨11,2⟩,some true,none⟩
def stopped (indication : Pause.Docket.Indication) (duration : Nat) : File :=
  {base with current:={base.current with signs:=[indication],duration:=duration}}
def paused := stopped sign 7

theorem suspension :
    run {base with current:={base.current with signs:=[sign]}} changed=[owed 60] ∧
    run paused changed=[⟨some (due 60),[],true,false,.wait⟩] ∧
    run paused normal=run paused changed ∧
    run {paused with cut:=⟨18,9⟩} changed=[⟨some (due 60),[],true,false,.wait⟩] ∧
    run {paused with cut:=⟨19,0⟩} changed=[owed 60] ∧
    run (stopped {sign with reasonable:=none} 7) changed=[] ∧
    run (stopped {sign with doc:=91} 7) changed=[] ∧
    run (stopped sign 8) changed=[] := by
  repeat' first | apply And.intro | rfl




theorem counterexamples :
    (¬∀ w v, run base w [19]=run base v [19]) ∧
    ¬(∀ i, standing i=some (some (due 60)) →
      ∃ z ∈ run i changed, z.action=.pay (due 60)) := by
  constructor
  · intro h
    have k := h normal changed
    have a : run base normal [19]=[owed 60] := rfl
    have b : run base changed [19]=[unmet 60] := rfl
    rw [a,b] at k
    cases k
  · intro h
    obtain ⟨z,m,p⟩ := h more rfl
    rw [documentary.2.1] at m
    cases m with
    | head => cases p
    | tail _ no => cases no


theorem witness :
    owed 60 ∈ (report base terms changed).2 ∧
    Owes (due 60) 3 1 .doAct (.money 1) 60 ∧ (due 60).units+received base=100 := by
  have m : owed 60 ∈ (report base terms normal).2 := by rw [simultaneous.1]; simp
  have a := preserves (b:=due 60) changed m rfl (by
    intro k h y
    have key : k=42 := by simpa [terms,signed] using h
    subst k
    cases y <;> rfl)
  exact ⟨a.1,a.2.2.2.1,a.2.2.2.2.2.1⟩

theorem incomplete :
    let v := {changed with statements:=[]}
    ∃ z, z ∈ (report base terms normal).2 ∧ z ∈ (report base terms v).2 ∧
      z.debt=some (due 60) ∧ z.defects=[] ∧ z.held=false ∧ z.failed=false := by
  intro v
  refine shared base terms normal v (some (due 60)) [] false (fun _ => false) rfl ?_ ?_
  all_goals
    intro k h
    have key : k=42 := by simpa [terms,signed] using h
    subst k
    rfl

end Dogma.Guarantee.ExternalThree.Tests
