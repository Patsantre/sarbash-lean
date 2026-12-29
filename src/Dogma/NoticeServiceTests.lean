import Dogma.NoticeService
set_option autoImplicit false
namespace Dogma.Repeat.NoticeService.Tests
open NoticeThing (Transfer Letter Mail)
open Accepted.Completion (Scope)

def t (p : Nat) : Moment := ⟨5,p⟩

def file (o : Object) (n pos : Nat) : Transfer :=
  let b : Bond := ⟨7,51,31,.agreement,1,2,.doAct,o,n⟩
  let a : Item Delivery := ⟨61,51,t pos,⟨7,1,2,o,n⟩⟩
  let d : Item Accepted.Decision := ⟨62,51,t 12,⟨2,7,61,.yes⟩⟩
  let p : Personal.Instrument :=
    {id := 81, debtor := 1, creditor := 2, surety := 3, formation := .writtenAgreement,
     effectiveFrom := 5, scope := .specified 7, totalPaymentLimit := some 25,
     covers := fun v => v == .damages}
  ⟨⟨b,t 5,none⟩,⟨⟨b,t 10,[⟨.term,9⟩]⟩,⟨a,9,true⟩,false,d,[],false⟩,.paid,
    ⟨p,.document 51,[b],[51],t 6,0⟩,none⟩

def svc := file (.service 41) 4 10
def late := file (.thing 41) 1 11
def job := file (.work 41) 4 10
def later := file (.service 41) 4 11
def author := Scope.decision .acceptance
def quote := Scope.decision .quotation
def closed : Immediate.Scope := ⟨.yes,.yes⟩
def box (ls : List Letter) : Mail := ⟨t 16,closed,closed,ls⟩
def empty (pos : Nat) : Mail := ⟨t pos,⟨.no,.yes⟩,⟨.no,.yes⟩,[]⟩
def send (x : Transfer) (p : Nat) (got : Option Immediate.Stamp := none) : Letter :=
  ⟨x.notice.reference,⟨61,7,1,3,⟨t p,.yes⟩,got⟩,none⟩
def posted := send svc 13
def received := send svc 13 (some ⟨t 15,.no⟩)
def premature := send svc 11 (some ⟨t 15,.yes⟩)
def answer (x : Transfer) (ev : Evidence) :=
  let d := x.record.decision
  {x with record := {x.record with decision := {d with what := {d.what with finalReceipt := ev}}}}
def change (x : Transfer) (m : Delivery) :=
  {x with record := {x.record with goods := {x.record.goods with act := {x.act with what := m}}}}

def run (v : Scope) (x : Transfer) (s := empty 16) (b := Background.ordinary) :=
  evaluate (.act v x b) s
def duties (v : Scope) (x : Transfer) (s := empty 16) (b := Background.ordinary) :=
  (run v x s b).map Row.duty
def readings (v : Scope) (x : Transfer) (s : Mail) (b := Background.ordinary) :=
  (run v x s b).map fun y => y.mail.map (fun r => (r.sent,r.delivered))
def phases (v : Scope) (x : Transfer) (pos := 16) :=
  (run v x (empty pos)).map fun y => (y.event,y.duty.map Duty.since)



theorem service41 :
    NoticeThing.duty (.handover svc) = none ∧ svc.live = true ∧
    run author svc (box [received]) =
      [⟨some ⟨⟨61,51,t 10,⟨7,1,2,.service 41,4⟩⟩,false,some true,some (t 12),.ended,
        some (t 12)⟩,some .stays,
        some ⟨.goods svc.file.debt svc.act 3 81,t 12⟩,[(received,.dated ⟨t 15,.no⟩)],
        some ⟨svc.notice,[(received,.dated ⟨t 15,.no⟩)],.performed,.missed⟩⟩] ∧
    duties .delivery svc = [some ⟨svc.notice,t 10⟩] ∧
    duties quote svc = [some ⟨svc.notice,t 12⟩] ∧
    duties .delivery job = [some ⟨job.notice,t 10⟩] ∧
    NoticeThing.duty (.handover job) = some job.notice := by
  repeat' first | apply And.intro | rfl

theorem timeline :
    phases author svc 9 = [] ∧
    phases author svc 10 = [(some ⟨svc.act,false,none,none,.noConclusion,none⟩,none)] ∧
    phases author svc 11 = phases author svc 10 ∧
    phases author svc 12 =
      [(some ⟨svc.act,false,some true,some (t 12),.ended,some (t 12)⟩,some (t 12))] ∧
    phases .delivery svc 10 =
      [(some ⟨svc.act,false,some true,some (t 10),.ended,some (t 10)⟩,some (t 10))] ∧
    readings author svc (empty 12) = [some (.pending,.pending)] := by
  repeat' first | apply And.intro | rfl

theorem acceptedDelay :
    NoticeThing.duty (.handover late) = none ∧
    Accepted.After.acceptedLate late.record (t 12) = true ∧
    phases author late 11 = [(some ⟨late.act,true,none,none,.noConclusion,none⟩,none)] ∧
    phases author late 12 =
      [(some ⟨late.act,true,some true,some (t 12),.ended,some (t 12)⟩,some (t 12))] ∧
    phases quote late 12 =
      [(some ⟨late.act,true,some true,some (t 12),.noConclusion,none⟩,none)] ∧
    duties .delivery late = [none] ∧
    duties author later = [some ⟨later.notice,t 12⟩] ∧
    readings author late (box [send late 13 (some ⟨t 15,.yes⟩)]) =
      [some (.performed,.performed)] := by
  repeat' first | apply And.intro | rfl

theorem decisions :
    phases author (answer svc .no) =
      [(some ⟨svc.act,false,some false,none,.remains,none⟩,none)] ∧
    (Quality.count svc.record.order svc.record.goods (t 12)).openAmount = 0 ∧
    phases author (answer svc .unknown) =
      phases author (answer svc .no) ++ phases author svc ∧
    readings author (answer svc .unknown) (box [posted]) = [none,some (.performed,.missed)] ∧
    phases author (answer svc .conflict) = [] ∧
    duties .delivery (answer svc .no) = [some ⟨svc.notice,t 10⟩] ∧
    duties author (answer late .no) = [none] ∧
    duties author (answer late .unknown) = [none,some ⟨late.notice,t 12⟩] := by
  repeat' first | apply And.intro | rfl

theorem channels :
    readings author svc (box [posted]) = [some (.performed,.missed)] ∧
    readings author svc {box [posted] with delivered := ⟨.yes,.unknown⟩} =
      [some (.performed,.unknown)] ∧
    readings author svc (box [{posted with undated := some .unknown}]) =
      [some (.performed,.unknown)] ∧
    readings author svc (box [send svc 13 (some ⟨t 16,.yes⟩)]) =
      [some (.performed,.performed)] ∧
    readings author svc (box [send svc 13 (some ⟨t 17,.yes⟩)]) =
      [some (.performed,.missed)] ∧
    readings author svc (box [send svc 13 (some ⟨t 13,.yes⟩)]) = [none] ∧
    readings author svc (box []) = [some (.missed,.missed)] := by
  repeat' first | apply And.intro | rfl


theorem falseStart :
    NoticeThing.valid svc.notice (box [premature]) = true ∧
    readings .delivery svc (box [premature]) = [some (.performed,.performed)] ∧
    readings author svc (box [premature]) = [none] ∧
    (run author svc (box [premature])).map Row.observed =
      [[(premature,.dated ⟨t 15,.yes⟩)]] ∧
    duties author svc (box [premature]) = [some ⟨svc.notice,t 12⟩] ∧
    readings author svc (box [send svc 12]) = [none] ∧
    readings author svc (box [send svc 13]) = [some (.performed,.missed)] := by
  repeat' first | apply And.intro | rfl

def foreignAct := change svc {svc.act.what with object := .service 42}
def short := change svc {svc.act.what with units := 3}
def noService := {svc with record := {svc.record with goods := {svc.record.goods with received := false}}}
def sign (k p : Nat) :=
  let d := svc.record.decision
  {svc with record := {svc.record with decision :=
    {d with what := {d.what with forEvent := k,byWhom := p}}}}

theorem signatureAlone :
    foreignAct.record.decision.what.finalReceipt = .yes ∧
    duties author foreignAct = [] ∧ duties author short = [] ∧ duties author noService = [] ∧
    duties author (sign 60 2) = [] ∧ duties author (sign 61 1) = [] ∧
    duties author (change svc {svc.act.what with giver := 3}) = [] ∧
    duties author (change svc {svc.act.what with recipient := 3}) = [] ∧
    duties author (file (.service 41) 0 10) = [] ∧
    duties author (file (.service 41) 4 12) = [] ∧
    duties author {svc with cause := .release} = [] ∧
    duties author {svc with record := {svc.record with otherGround := true}} = [none] ∧
    duties author {svc with record := {svc.record with faulty := true}} = [] ∧
    duties author {svc with record := {svc.record with goods := {svc.record.goods with place := 8}}} = [] := by
  repeat' first | apply And.intro | rfl

def wrongPerson (from_ to_ : Person) :=
  {posted with message := {posted.message with sender := from_,recipient := to_}}

theorem noSwap :
    readings author svc (box [send (file (.service 42) 4 10) 13]) = [none] ∧
    readings author svc (box [send later 13]) = [none] ∧
    readings author svc (box [send job 13]) = [none] ∧
    readings author svc (box [wrongPerson 4 3]) = [none] ∧
    readings author svc (box [wrongPerson 1 4]) = [none] ∧
    readings author svc (box [{posted with about := {posted.about with instrument := 82}}]) = [none] ∧
    readings author svc (box [posted,posted]) = [none] ∧
    duties author {file (.service 42) 4 10 with cover := svc.cover} = [none] ∧
    duties author {svc with cover := {svc.cover with spent := 25}} = [none] ∧
    duties author {svc with cover := {svc.cover with spent := 24}} = [some ⟨svc.notice,t 12⟩] := by
  repeat' first | apply And.intro | rfl

def stopped (p : Nat) := {svc with stopped := some (t p)}
theorem interval :
    (stopped 11).live = true ∧ duties .delivery (stopped 11) = [some ⟨svc.notice,t 10⟩] ∧
    duties author (stopped 11) = [none] ∧ duties author (stopped 12) = [none] ∧
    duties author (stopped 13) = [some ⟨svc.notice,t 12⟩] ∧
    duties author {svc with cover := {svc.cover with signed := t 11}} = [none] := by
  repeat' first | apply And.intro | rfl

def moved (who : Person) : Change :=
  ⟨{svc.file.debt with debtor := 4},91,⟨⟨81,91,3,1,5,5,1⟩,t 7,7,8⟩,
    .fixed,.dispatch,[],[⟨⟨81,91,who,true,some [1],5⟩,9⟩]⟩
def previous (who : Person) : Offer :=
  ⟨⟨{svc.act with uid := 60,time := t 7},true,false⟩,⟨60,who,t 8⟩⟩

theorem changeAndRefusal :
    status svc (.replacement (moved 3)) = some .stays ∧
    status svc (.replacement (moved 4)) = some .waiting ∧
    duties author svc (empty 16) (.replacement (moved 3)) = [some ⟨svc.notice,t 12⟩] ∧
    duties author svc (empty 16) (.replacement (moved 4)) = [none] ∧
    readings author svc (box [wrongPerson 4 3]) (.replacement (moved 3)) = [none] ∧
    readings author svc (box [posted]) (.replacement (moved 3)) = [some (.performed,.missed)] ∧
    status svc (.proposal (previous 2)) = some .gone ∧
    status svc (.proposal (previous 1)) = some .stays ∧
    duties author svc (empty 16) (.proposal (previous 2)) = [none] ∧
    duties author svc (empty 16) (.proposal (previous 1)) = [some ⟨svc.notice,t 12⟩] := by
  repeat' first | apply And.intro | rfl

theorem certaintyCases :
    certainty author svc .ordinary (empty 12) = .yes ∧
    certainty author (answer svc .no) .ordinary (empty 12) = .no ∧
    certainty author (answer svc .unknown) .ordinary (empty 12) = .unknown ∧
    certainty author (answer svc .conflict) .ordinary (empty 12) = .conflict ∧
    certainty author late .ordinary (empty 12) = .yes ∧
    certainty quote late .ordinary (empty 12) = .no ∧
    certainty author svc .ordinary (box [premature]) = .yes := by
  repeat' first | apply And.intro | rfl




def older := {svc with file := {svc.file with born := ⟨1,1⟩},cover := {svc.cover with
  signed := ⟨2,1⟩,guaranty := {svc.cover.guaranty with effectiveFrom := 2}}}
def elapsed (v : Life.Surety.Clock) := Background.replacement
  {moved 3 with course := ⟨⟨81,91,3,1,3,4,1⟩,⟨3,1⟩,2,1⟩,clock := v}

theorem twoClocks :
    status older (elapsed .dispatch) = some .gone ∧
    status older (elapsed .receipt) = some .stays ∧
    duties author older (empty 16) (elapsed .dispatch) = [none] ∧
    duties author older (empty 16) (elapsed .receipt) = [some ⟨svc.notice,t 12⟩] ∧
    readings author older (box [posted]) (elapsed .receipt) = [some (.performed,.missed)] := by
  repeat' first | apply And.intro | rfl


theorem family (j n : Nat) (pos : 0 < n) :
    let x := file (.service j) n 10
    certainty author x .ordinary (empty 12) = .yes ∧
    (∃ y ∈ evaluate (.act .delivery x .ordinary) (empty 12),
      y.duty = some ⟨x.notice,t 10⟩) := by
  let x := file (.service j) n 10
  have fit : Qualifies x.file.debt x.act := ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,pos⟩
  have f : Facts x (t 12) := by
    refine ⟨.inr ⟨j,rfl⟩,rfl,rfl,⟨rfl,(show (1 : Nat) ≠ 2 by decide),pos,rfl,(Trace.ordered_iff ..).mp rfl,?_⟩,
      rfl,rfl,rfl,(Standard.correct_iff ..).mp rfl,rfl⟩
    intro a m
    have same : a = x.act := by simpa using m
    rw [same]
    exact ⟨fit,rfl,rfl⟩
  have frame : Accepted.Frame x.record (t 12) :=
    ⟨fit,rfl,rfl,rfl,rfl,rfl,rfl,(show (62 : Nat) ≠ 61 by decide),rfl,rfl,.nil,by simp [x,file]⟩
  have l : x.Protected := by
    have identified : x.named = true := by rw [Transfer.named,beq_iff_eq]; rfl
    apply (Transfer.live_iff ..).mp
    rw [Transfer.live]
    simp only [identified]
    rfl
  exact ⟨(certain_iff ..).mpr ⟨⟨f,⟨frame,rfl,rfl,.inl rfl⟩,⟨l,trivial,rfl,by simp [x,file]⟩,rfl⟩,rfl⟩,
    (possible_iff ..).mpr ⟨f,⟨rfl,rfl⟩,(atAct x).mpr l,rfl⟩⟩

end Dogma.Repeat.NoticeService.Tests
