import Dogma.RetryPaperDemand


set_option autoImplicit false
namespace Dogma.RetryPaper.Tests
open Redress Redress.Cooperate

def atDay (d : Nat) : Moment := ⟨d,1⟩
def bond : Bond := ⟨7,2,5,.agreement,10,20,.doAct,.money 1,100⟩
def pay (id n d : Nat) : Item Delivery := ⟨id,2,atDay d,⟨7,10,20,.money 1,n⟩⟩
def ask (k d : Nat) : Receipt.Address := ⟨7,k,10,20,atDay d⟩
def send (k : Nat) (u : Moment) : Receipt.Address := ⟨7,k,20,10,u⟩
def offer : Offer := ⟨pay 10 33 4,1,true,some (ask 10 4)⟩
def note : Receipt.DebtPaper := ⟨41,7,10,20,atDay 1⟩
def fromTime : Moment := ⟨5,2⟩
def toTime : Moment := ⟨8,3⟩
def refusal : Notice := ⟨⟨send 10 fromTime,.issue⟩,some 41⟩
def subject : Pair := (offer,refusal)
def separate (k n : Nat) (u : Moment) : Receipt.Reply := ⟨send k u,some n,false,none⟩
def wrong := separate 10 32 (atDay 6)
def right := separate 10 33 toTime
def proof67 := separate 9 67 (atDay 3)
def f : File :=
  ⟨bond,pay 9 67 2,⟨true,false,true,[],.citation,.ordinary⟩,[⟨.term,1⟩],atDay 4,atDay 12,
    ⟨.last,.always⟩,some note,true,true,none,[offer],[refusal],[wrong,right]⟩
def demand : Letter := ⟨⟨22,2,atDay 9,⟨7,20,10,some (atDay 10)⟩⟩,100,some 41⟩
def story : Story := ⟨f,[demand]⟩
def block : Delay.Span := ⟨bond,⟨67,100⟩,fromTime,toTime,false,true⟩

theorem witness :
    Admissible f ∧
    (account f f.cut=⟨67,33,0⟩) ∧
    Receipt.hold (facts f subject fromTime) f.mode=some 33 ∧
    Receipt.hold (facts f subject (atDay 6)) f.mode=some 33 ∧
    Receipt.hold (facts f subject toTime) f.mode=none ∧
    Receipt.late (facts f subject fromTime) f.mode .general=true ∧
    Receipt.late (facts f subject f.cut) f.mode .general=false ∧
    (Receipt.after (facts f subject fromTime).scene).openAmount=33 ∧
    fixes f subject wrong=false ∧ fixes f subject right=true ∧
    interval f subject=some block ∧
    Portion.Period.past (tender f subject f.cut (some (untilPaper f subject)))
      (request f subject) f.mode .general=some block ∧
    calendar f=⟨bond,atDay 4,[(⟨0,67⟩,atDay 2)],[block]⟩ := by
  refine ⟨(valid_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

def InWindow (u : Moment) := fromTime.through u=true ∧ u.earlier toTime=true

theorem exact (i : Nat) (u : Moment) :
    Shield f i u ↔ (67≤i ∧ i<100) ∧ InWindow u := by
  rw [← paused_iff]
  have book : calendar f=⟨bond,atDay 4,[(⟨0,67⟩,atDay 2)],[block]⟩ := rfl
  rw [book]
  change ((Delay.affects bond i block && Delay.ongoing block u && true) || false)=true ↔ _
  have size : Delay.affects bond i block=decide (67≤i ∧ i<100) := by
    change (true && true && decide (67≤i ∧ i<100) && true)=_
    simp
  rw [size]
  simp [InWindow,Delay.ongoing,block]

theorem live (u : Moment) :
    held f subject u=some 33 ↔ InWindow u := by
  rw [receipt_iff,show interval f subject=some block from rfl]
  simp [Delay.ongoing,InWindow,block,subject,offer,pay]

theorem precisely (u : Moment) (i : Nat) (lo : 67≤i) (hi : i<100)
    (past : f.due.earlier u=true) :
    (Delay.creditor (calendar f) i u=true ↔ InWindow u) ∧
    (Delay.lateDebt (calendar f) i u=false ↔ InWindow u) ∧
    (ForcedUse.sanction (calendar f) i u true=false ↔ InWindow u) := by
  have a : Delay.openAt (calendar f) i u=true := (open_paid ..).mpr ⟨hi,.inl lo⟩
  have z := (no_penalty_iff f i u rfl a past).trans (by rw [exact]; simp [lo,hi] :
    Shield f i u ↔ InWindow u)
  exact ⟨by rw [creditor_iff,exact]; simp [lo,hi],
    by simpa only [ForcedUse.sanction,show Foreign.cashBond (calendar f).debt=true from rfl,
      Bool.true_and,Bool.and_true] using z,z⟩

theorem whole_iff (u : Moment) : Whole f u ↔ InWindow u := by
  constructor
  · exact fun k => ((exact 67 u).mp (k 67 (by decide) (by decide))).2
  exact fun k i l r => (exact i u).mpr ⟨⟨l,r⟩,k⟩

theorem daily (u : Moment) (over : f.due.earlier u=true) (a : Fault.File) :
    (Forfeit.daily (calendar f) a u).late=false ↔ InWindow u := by
  have paid : f.paid.time.through u=true := by
    change (atDay 2).through u=true
    change (atDay 4).earlier u=true at over
    simp only [Moment.before_iff,Moment.through_iff,atDay] at *
    omega
  exact (daily_iff f u a paid over).trans (whole_iff u)

def title : Forfeit.Title := ⟨bond,.delay,atDay 1,none,.money 1,⟨.contract,⟨0,100,none⟩⟩⟩
def fault (d : Nat) : Fault.File :=
  let no : Fault.Finding := ⟨atDay 12,.no⟩
  ⟨⟨true,true,none,.unrelated,.general⟩,⟨bond,atDay d,.none⟩,
    ⟨atDay 12,.yes⟩,none,⟨no,no⟩,[],some (atDay 12)⟩
def book (d : Nat) := ledger f title .business .text fault atDay d

theorem protected_bill (choice : Forfeit.Choice) (n : Nat) :
    Forfeit.bill (book 6) choice 3=some n ↔
      n=0 ∧ ∀ j, 6≤j → j<9 → choice j=false := by
  apply bill_iff
  intro j l r
  rw [whole_iff]
  change j=j ∧ (atDay j).through (atDay 12)=true ∧ (atDay 2).through (atDay j)=true ∧ _
  simp only [InWindow,Moment.through_iff,Moment.before_iff,fromTime,toTime,atDay]
  simp
  omega

theorem no_sum : Forfeit.bill (book 6) (fun _ => false) 3=some 0 ∧
    Forfeit.bill (book 6) (fun _ => true) 3≠some 0 := by
  rw [protected_bill,Ne,protected_bill]
  exact ⟨⟨rfl,fun _ _ _ => rfl⟩,fun h => Bool.noConfusion (h.2 6 (by decide) (by decide))⟩

theorem snapshots :
    read story (atDay 5) 67=some ⟨⟨67,33,0⟩,67,true,[],[],false,true⟩ ∧
    read story fromTime 66=some ⟨⟨67,33,0⟩,67,true,[],[],false,false⟩ ∧
    read story fromTime 67=some ⟨⟨67,33,0⟩,67,true,[],[],true,false⟩ ∧
    read story (atDay 6) 99=some ⟨⟨67,33,0⟩,67,true,[],[],true,false⟩ ∧
    read story ⟨8,2⟩ 100=some ⟨⟨67,33,0⟩,67,true,[],[],false,false⟩ ∧
    read story ⟨8,2⟩ 99=some ⟨⟨67,33,0⟩,67,true,[],[],true,false⟩ ∧
    read story toTime 67=some ⟨⟨67,33,0⟩,67,true,[],[],false,true⟩ ∧
    read story (atDay 9) 67=some ⟨⟨67,33,0⟩,67,true,[],[],false,true⟩ ∧
    read story (atDay 10) 67=some ⟨⟨67,33,0⟩,67,true,[demand],[demand],false,true⟩ ∧
    excess f f.cut demand=67 ∧ (account f f.cut).extra=0 := by
  repeat' first | apply And.intro | rfl



theorem both_sides :
    Forfeit.bill (book 5) (fun j => j==5 || j==9) 5=some 6600 ∧
    Forfeit.bill (book 5) (fun _ => true) 5=none ∧
    Forfeit.bill (book 5) (fun _ => false) 5=none := by
  repeat' first | apply And.intro | rfl

def rights (g : File) (t : Moment) := Delay.creditor (calendar g) 67 t
def atEnd (rs : List Receipt.Reply) := rights {f with replies:=rs} f.cut



theorem challenge :
    finish {f with replies:=[right,wrong]} subject=toTime ∧
    finish {f with replies:=[separate 10 33 (atDay 9),right,wrong]} subject=toTime ∧
    atEnd [wrong]=true ∧ atEnd [wrong,right]=false ∧
    atEnd [separate 10 33 (atDay 3)]=true ∧
    atEnd [separate 10 33 (atDay 13)]=true ∧
    atEnd [separate 10 33 f.cut]=false ∧
    atEnd [separate 11 33 toTime]=true ∧
    atEnd [{right with address:={right.address with debt:=8}}]=true ∧
    atEnd [{right with address:={right.address with sender:=30}}]=true ∧
    atEnd [{right with address:={right.address with recipient:=30}}]=true ∧
    atEnd [separate 10 100 toTime,proof67]=true ∧
    interval {f with replies:=[separate 10 33 fromTime]} subject=none ∧
    interval {f with replies:=[separate 10 33 (atDay 5)]} subject=none ∧
    read story (atDay 1) 67=none ∧ read story (atDay 13) 67=none := by
  repeat' first | apply And.intro | rfl

def actAt (o : Offer) := rights {f with offers:=[o]} (atDay 6)
def denialAt (a : Receipt.Address) :=
  rights {f with notices:=[⟨⟨a,.issue⟩,some 41⟩]} (atDay 6)

theorem addresses :
    actAt {offer with site:=2}=false ∧ actAt {offer with timely:=false}=false ∧
    actAt {offer with act:=pay 10 32 4}=false ∧ actAt {offer with act:=pay 10 34 4}=false ∧
    actAt {offer with act:={offer.act with what:={offer.act.what with recipient:=30}}}=false ∧
    actAt {offer with ask:=none}=false ∧ actAt {offer with ask:=some (ask 10 5)}=false ∧
    actAt {offer with ask:=some (ask 9 4)}=false ∧
    actAt {offer with ask:=some {ask 10 4 with sender:=11}}=false ∧
    actAt {offer with ask:=some {ask 10 4 with recipient:=21}}=false ∧
    denialAt {refusal.denial.address with sender:=10}=false ∧
    denialAt {refusal.denial.address with recipient:=20}=false ∧
    denialAt {refusal.denial.address with debt:=6}=false ∧
    denialAt (send 9 fromTime)=false ∧ denialAt (send 10 (atDay 3))=false ∧
    rights {f with notices:=[{refusal with original:=some 42}]} (atDay 6)=false ∧
    rights {f with paper:=some {note with debt:=6}} (atDay 6)=false ∧
    rights {f with paper:=some {note with issuedTo:=21}} (atDay 6)=false ∧
    rights {f with paper:=some {note with atTime:=atDay 5}} (atDay 6)=false ∧
    rights {f with paper:=none,notices:=[{refusal with original:=none}]} (atDay 6)=true := by
  repeat' first | apply And.intro | rfl

def unable := {f with ready:=false}
def lapse := {f with lost:=some (atDay 7)}
def accepted := {facts f subject fromTime with
  scene:={(facts f subject fromTime).scene with accepted:=true}}

theorem limiting_cases :
    Receipt.late (facts unable subject fromTime) f.mode .special=true ∧
    Receipt.late (facts unable subject fromTime) f.mode .general=false ∧
    interval unable subject=none ∧
    rights lapse (atDay 6)=true ∧ rights lapse (atDay 7)=false ∧
    held lapse subject (atDay 7)=none ∧
    ForcedUse.sanction (calendar lapse) 67 (atDay 7) true=true ∧
    rights {f with lost:=some fromTime} fromTime=false ∧
    rights f f.due=false ∧ ForcedUse.sanction (calendar f) 67 f.due true=false ∧
    Receipt.hold accepted f.mode=none ∧ (Receipt.after accepted.scene).openAmount=0 ∧
    document accepted f.mode .general false toTime=none ∧
    valid {f with paid:={f.paid with what:={f.paid.what with recipient:=30}}}=false ∧
    valid {f with paid:={f.paid with uid:=10}}=false := by
  repeat' first | apply And.intro | rfl

def next : Offer := ⟨pay 11 33 6,1,true,some (ask 11 6)⟩
def again : Notice := ⟨⟨send 11 (atDay 7),.issue⟩,some 41⟩
def twice :=
  {f with offers:=[offer,next], notices:=[refusal,again], replies:=[wrong,right,separate 11 33 (atDay 9)]}

theorem overlap :
    valid twice=true ∧
    held twice subject toTime=none ∧ held twice (next,again) toTime=some 33 ∧
    interval twice (next,refusal)=none ∧ interval twice (offer,again)=none ∧
    (calendar twice).barriers=[block,⟨bond,⟨67,100⟩,atDay 7,atDay 9,false,true⟩] ∧
    rights twice toTime=true ∧ rights twice (atDay 9)=false ∧
    rights {twice with notices:=[refusal]} toTime=false ∧
    rights {twice with replies:=[separate 11 33 toTime]} (atDay 9)=true ∧
    (account twice f.cut).openAmount=33 ∧
    (Forfeit.daily (calendar twice) (fault 7) (atDay 7)).base=0 ∧
    (Forfeit.daily (calendar twice) (fault 9) (atDay 9)).base=33 ∧
    read ⟨{twice with offers:=[offer,{next with act:=pay 10 33 6}]},[]⟩ toTime 67=none := by
  repeat' first | apply And.intro | rfl

def give (k num : Nat) (original : Bool) (text : Option Nat) (u : Moment) : Receipt.Reply :=
  ⟨send k u,none,false,some ⟨num,original,text⟩⟩
def returnIt := give 10 41 true none (atDay 9)
def retain : Notice := ⟨⟨send 10 fromTime,.handBack⟩,some 41⟩
def twoDuties := {f with notices:=[refusal,retain]}
def release (r : Receipt.Reply) := {twoDuties with replies:=[wrong,right,r]}



theorem originals :
    retained f toTime=true ∧ rights f toTime=false ∧
    held twoDuties subject toTime=none ∧ held twoDuties (offer,retain) toTime=some 33 ∧
    rights twoDuties toTime=true ∧ rights (release returnIt) (atDay 9)=false ∧
    rights (release (give 10 41 false (some 33) (atDay 9))) f.cut=true ∧
    rights (release (give 10 42 true (some 33) (atDay 9))) f.cut=true ∧
    rights (release {returnIt with address:={returnIt.address with recipient:=11}}) f.cut=true ∧
    atEnd [give 10 41 true (some 33) toTime]=false ∧
    atEnd [give 10 41 true (some 32) toTime]=true ∧
    atEnd [give 11 41 true (some 33) toTime]=true ∧
    rights (release (give 11 41 true (some 32) (atDay 9))) f.cut=false ∧
    rights (release (give 10 41 true none (atDay 3))) toTime=false ∧
    valid {f with replies:=[returnIt,give 10 41 true (some 33) f.cut]}=false := by
  repeat' first | apply And.intro | rfl

def impossible :=
  {f with returnable:=false,notices:=[⟨⟨send 10 fromTime,.explain⟩,some 41⟩]}
theorem mark :
    rights impossible toTime=true ∧
    rights {impossible with replies:=[{wrong with lossMark:=true}]} f.cut=true ∧
    rights {impossible with replies:=[{right with lossMark:=true}]} toTime=false ∧
    rights {impossible with notices:=[retain]} (atDay 6)=false := by
  repeat' first | apply And.intro | rfl

def proved := {f with replies:=[proof67,wrong,right]}
def safe := {f with replies:=[proof67,wrong,right,returnIt]}
def only33 := {demand with amount:=33}
def outside := {demand with cites:=some 42}
def arrives (q : DemandTime.Call) :=
  arrivals ⟨f,[{demand with call:={demand.call with what:=q}}]⟩ f.cut

theorem risk_and_call :
    signed f f.cut=false ∧ retained f f.cut=true ∧
    signed proved f.cut=true ∧ risk proved f.cut=67 ∧
    risk {f with replies:=[wrong,right,returnIt]} f.cut=67 ∧
    risk safe (atDay 9)=0 ∧ risk safe f.cut=0 ∧
    read ⟨safe,[]⟩ (atDay 6) 67=some ⟨⟨67,33,0⟩,67,true,[],[],true,false⟩ ∧
    read ⟨safe,[demand]⟩ f.cut 67=some ⟨⟨67,33,0⟩,0,false,[demand],[demand],false,true⟩ ∧
    read ⟨f,[only33]⟩ f.cut 67=some ⟨⟨67,33,0⟩,67,true,[only33],[],false,true⟩ ∧
    excess f f.cut only33=0 ∧ excess f f.cut {demand with amount:=34}=1 ∧
    repeated ⟨f,[]⟩ f.cut=[] ∧
    arrivals ⟨f,[outside]⟩ f.cut=[outside] ∧
    citesOriginal f outside=false ∧ citesOriginal f demand=true ∧
    arrives {demand.call.what with byWhom:=21}=[] ∧ arrives {demand.call.what with toWhom:=11}=[] ∧
    arrives {demand.call.what with key:=8}=[] ∧ arrives {demand.call.what with received:=none}=[] ∧
    arrives {demand.call.what with received:=some (atDay 8)}=[] ∧
    arrivals ⟨f,[{demand with call:={demand.call with deal:=3}}]⟩ f.cut=[] ∧
    arrivals ⟨f,[{demand with call:={demand.call with time:=atDay 2}}]⟩ f.cut=[] ∧
    (account safe f.cut)=(account f f.cut) := by
  repeat' first | apply And.intro | rfl

def cost : Loss := ⟨58,2,7,10,20,atDay 7,true,1,4⟩
def evidence (v : Evidence) : Defence := ⟨⟨atDay 10,v⟩,[],some (atDay 11)⟩
def award (g : File) (l : Loss) (v : Evidence) :=
  damages g subject l (evidence v)
def compensation : Bond := ⟨58,2,7,.derived 7,20,10,.doAct,.money 1,4⟩

theorem consequence :
    held f subject f.cut=none ∧ award f cost .no=some compensation ∧
    award f cost .yes=none ∧ award f {cost with linked:=false} .no=none ∧
    award f {cost with victim:=20} .no=none ∧ award f {cost with units:=0} .no=none ∧
    award f {cost with atTime:=atDay 4} .no=none ∧
    award unable cost .no=none ∧ award {f with notices:=[]} cost .no=none ∧
    award {f with replies:=[separate 10 33 fromTime]} cost .no=none ∧
    (account f f.cut).openAmount=33 ∧ excess f f.cut demand=67 := by
  repeat' first | apply And.intro | rfl

theorem missing_entry :
    held {f with notices:=[]} subject fromTime=none ∧
    interval {f with offers:=[]} subject=none ∧
    interval {f with offers:=[{offer with ask:=none}]} subject=none ∧
    (residual f f.cut).matches (content f demand)=false ∧
    (residual f f.cut).matches (content f only33)=true ∧
    (residual safe f.cut).answer=(residual f f.cut).answer := by
  repeat' first | apply And.intro | rfl



theorem exact_status (u : Moment) (late : f.due.earlier u=true)
    (seen : u.through (atDay 12)=true) :
    Forfeit.status .business .text title (Forfeit.daily (calendar f) (fault u.day) u) f.cut=.no ↔
      InWindow u := by
  have bounds : f.paid.time.through u=true ∧ u.inside title.effective f.cut=true ∧
      ¬ f.cut.earlier u=true := by
    change (atDay 4).earlier u=true at late
    change (atDay 2).through u=true ∧ u.inside (atDay 1) (atDay 12)=true ∧ ¬ (atDay 12).earlier u=true
    simp only [Moment.inside,Bool.and_eq_true,Moment.before_iff,Moment.through_iff,atDay] at *
    omega
  rw [← whole_iff]
  apply status_iff f u (fault u.day) .business .text title bounds.1 late rfl rfl bounds.2.1 (by simp [title]) ⟨1,rfl⟩
  have cut : (atDay 12).earlier u=false := by rw [← Bool.not_eq_true]; exact bounds.2.2
  change Fault.liable (Fault.resolve .business .text
    {fault u.day with breach:=⟨bond,u,.missing⟩} (atDay 12))=.yes
  simp only [Fault.resolve,Fault.invalidRecord,Fault.attributed,fault,Option.any,cut,seen]
  rfl

theorem joint :
    Findings story (atDay 10) 67 ⟨⟨67,33,0⟩,67,true,[demand],[demand],false,true⟩ ∧
    award story.file cost .no=some compensation ∧
    (∀ u, held story.file subject u=some 33 ↔ InWindow u) ∧
    (∀ u, f.due.earlier u=true → u.through (atDay 12)=true →
      (Forfeit.status .business .text title (Forfeit.daily (calendar story.file) (fault u.day) u)
        story.file.cut=.no ↔ InWindow u)) :=
  ⟨(findings_iff ..).mp rfl,rfl,live,exact_status⟩



def old (r : Receipt.Reply) :=
  Portion.checked (tender f subject f.cut none) {request f subject with reply:=some r}
def laterWrong := separate 10 32 (atDay 9)

theorem last_fails :
    Receipt.hold (old laterWrong) f.mode=some 33 ∧
    Receipt.hold (old right) f.mode=none ∧
    held {f with replies:=[wrong,right,laterWrong]} subject f.cut=none ∧
    held {f with replies:=[laterWrong,right,wrong]} subject f.cut=none ∧
    rights {twice with replies:=[separate 10 33 (atDay 6)]} (atDay 6)=false ∧
    rights {twice with replies:=[separate 10 33 (atDay 6)]} (atDay 7)=true := by
  repeat' first | apply And.intro | rfl

def part32 :=
  {f with
    offers:=[{offer with act:=pay 10 32 4}]
    policy:={f.policy with provisions:=[⟨.terms,7,some 4,some 32⟩]}}



theorem one_exposed :
    Delay.creditor (calendar part32) 98 fromTime=true ∧
    Delay.lateDebt (calendar part32) 99 fromTime=true ∧
    (Forfeit.daily (calendar part32) (fault 5) fromTime).base=1 ∧
    Delay.creditor (calendar part32) 98 (atDay 6)=false ∧
    (Forfeit.daily (calendar part32) (fault 6) (atDay 6)).base=33 := by
  repeat' first | apply And.intro | rfl

end Dogma.RetryPaper.Tests
