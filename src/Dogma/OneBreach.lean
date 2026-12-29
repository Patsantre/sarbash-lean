import Dogma.IndemnityTests
import Dogma.BeforeLoss


set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Overdue.OneBreach
open Forfeit.Court
open Forfeit.Court.Work (Case atRate calendar)
open Redress.Fault.Trials (day)
open Overlap (Rule Clause Fine)
open Injury.Selection (Event)

def job := Work.Trials.job
def incident : Event := ⟨job.price,16,job.delivered,.missing⟩
def article : Clause := ⟨incident,.clause 19,.yes,.add⟩
def bar : Clause := {article with effect:=.choose}
def papers := Work.Trials.report

def fee (n : Nat) (ask : Bool) := do
  let after ← atRate job true 100 n
  let total := after / 10000
  Work.hear Work.Trials.written job (papers ask) n total (if ask then total/2 else total)

def charge (n : Nat) :=
  let a : Book := ⟨⟨job.price,.retention,some 1,.yes,0,0,0⟩,[],4,none⟩
  let lag := fun d => Evidence.ofOption (some (Redress.Delay.lateDebt (calendar job true) 0 (day d)))
  let q : Publication := ⟨7,true,.retailDeposit,1,1,4,1,3650⟩
  let r := published job.price ⟨job.price.creditor,.company 7⟩ .book 7 [q]
  price (capital .quotation a lag) r 1 n 365 (fun _ => 365)


structure Harm where
  source : Event
  suffered : Moment
  known : Moment
  cause : Bool
  amount : Nat
  deriving Repr, DecidableEq

def sustained (h : Harm) (c s : Moment) :=
  h.source == incident && h.cause && incident.stamp.through h.suffered &&
    h.suffered.through c && h.suffered.through h.known && h.known.through s &&
    incident.stamp.through c && Redress.Delay.lateDebt (calendar job true) 0 incident.stamp

theorem sustained_iff (h c s) : sustained h c s = true ↔
    h.source = incident ∧ h.cause = true ∧ incident.stamp.through h.suffered = true ∧
    h.suffered.through c = true ∧ h.suffered.through h.known = true ∧ h.known.through s = true ∧
    incident.stamp.through c = true ∧ Redress.Delay.lateDebt (calendar job true) 0 incident.stamp = true := by
  simp only [sustained,Bool.and_eq_true,beq_iff_eq,and_assoc]

def keys : Overlap.Keys := ⟨9,10,11⟩
def belongs (h : Harm) (c s : Moment) :=
  h.source == incident && incident.stamp.through h.suffered &&
    h.suffered.through c && h.suffered.through h.known && h.known.through s &&
    incident.stamp.through c && Redress.Delay.lateDebt (calendar job true) 0 incident.stamp

theorem belongs_iff (h c s) : belongs h c s=true ↔
    h.source=incident ∧ incident.stamp.through h.suffered=true ∧
    h.suffered.through c=true ∧ h.suffered.through h.known=true ∧ h.known.through s=true ∧
    incident.stamp.through c=true ∧ Redress.Delay.lateDebt (calendar job true) 0 incident.stamp=true := by
  simp only [belongs,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem proofOfHarm (h c s) : sustained h c s=true ↔ belongs h c s=true ∧ h.cause=true := by
  rw [sustained_iff,belongs_iff]
  exact ⟨fun p => ⟨⟨p.1,p.2.2⟩,p.2.1⟩,fun p => ⟨p.1.1,p.2,p.1.2⟩⟩



def losses : Option Harm → Moment × Nat
  | none => (incident.stamp,0)
  | some h => if h.cause then (h.suffered,h.amount) else (incident.stamp,0)

def account (n : Nat) (ask : Bool) (x : Option Clause) (loss : Moment × Nat)
    (ps : Overlap.Dated.Tape) (use : Overlap.PaymentUse) :=
  let c : Moment := ⟨n,9⟩
  match charge n, fee n ask with
  | some i,some z =>
    let p : Fine := ⟨incident,.clause 7,.yes,z.result⟩
    let options := Overlap.plans incident .request c (day 7) [] x (some p)
    options.filterMap fun r =>
      (Overlap.Dated.settle incident keys c (day 7) loss.1 ps r i z.result loss.2 use).map
        fun q => (r,q)
  | _,_ => []


def docket (n : Nat) (ask : Bool) (x : Option Clause) (h : Harm)
    (ps : Overlap.Dated.Tape) (use := Overlap.PaymentUse.common) :=
  if belongs h ⟨n,9⟩ (day 7) then account n ask x (losses (some h)) ps use else []

def linked (n : Nat) (ask : Bool) (x : Option Clause) (h : Harm) (ps : Overlap.Dated.Tape) :=
  (docket n ask x h ps).map (fun z => z.2.remaining)

theorem inDocket (xs : List Rule) (f : Rule → Option Overlap.Dated.Account) (r a) :
    (r,a) ∈ xs.filterMap (fun k => (f k).map fun z => (k,z)) ↔ r ∈ xs ∧ f r=some a := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons k xs ih =>
    by_cases e : k=r
    · subst k
      cases g : f r <;> simp [List.filterMap,g,ih]
      simp [eq_comm]
    · cases g : f k <;> simp [List.filterMap,g,ih,Ne.symm e]

theorem docket_iff (n ask x h ps u r a) :
    (r,a) ∈ docket n ask x h ps u ↔
    belongs h ⟨n,9⟩ (day 7)=true ∧
    ∃ i z, charge n=some i ∧ fee n ask=some z ∧
      r ∈ Overlap.plans incident .request ⟨n,9⟩ (day 7) [] x
        (some ⟨incident,.clause 7,.yes,z.result⟩) ∧
      Overlap.Dated.settle incident keys ⟨n,9⟩ (day 7) (losses (some h)).1 ps r i z.result
        (losses (some h)).2 u=some a := by
  cases p : belongs h ⟨n,9⟩ (day 7) <;> cases i : charge n <;> cases z : fee n ask <;>
    simp [docket,account,p,i,z,inDocket,and_assoc]

def harm (n : Nat) : Harm := ⟨incident,incident.stamp,day 6,true,n⟩
def issue (n : Nat) (ask : Bool) (x : Option Clause) (loss : Nat) (ps : List (Item Overlap.Receipt)) :=
  linked n ask x (harm loss) ps

theorem onlyAfter (n ask x h ps out) (m : out ∈ linked n ask x h ps) :
    incident.stamp.through h.suffered = true ∧ h.suffered.through ⟨n,9⟩ = true ∧
    Redress.Delay.lateDebt (calendar job true) 0 incident.stamp = true := by
  obtain ⟨⟨r,a⟩,win,_⟩ := List.mem_map.mp m
  have u := (belongs_iff ..).mp ((docket_iff ..).mp win).1
  exact ⟨u.2.1,u.2.2.1,u.2.2.2.2.2.2⟩

def pay (n : Nat) : Item Overlap.Receipt :=
  ⟨71,4,⟨4,1⟩,⟨incident,⟨10,10,20,.money 1,n⟩,⟨4,2⟩⟩⟩

theorem before :
    charge 3=some 1 ∧ charge 4=some 2 ∧ charge 5=none ∧
    fee 4 false=some ⟨40,20,0,0,20⟩ ∧ fee 4 true=some ⟨40,20,0,10,10⟩ ∧
    fee 3 true=some ⟨30,20,0,5,5⟩ := by
  repeat' first | apply And.intro | rfl
def premature := {pay 8 with time:=⟨1,1⟩}
def hurt := {harm 19 with suffered:=day 4}
theorem timeline :
    issue 1 false none 19 []=[] ∧ issue 2 true (some article) 19 []=[] ∧
    issue 4 true (some article) 19 [premature]=[⟨2,10,7⟩] ∧
    issue 4 true (some article) 19 [{pay 8 with time:=⟨3,1⟩}]=[⟨2,2,7⟩] ∧
    linked 3 true (some article) hurt []=[] ∧
    linked 4 true (some article) hurt []=[⟨2,10,7⟩] ∧
    linked 4 true (some article) hurt
      [{pay 8 with time:=⟨3,1⟩,what:={(pay 8).what with transfer:=⟨11,10,20,.money 1,8⟩}}]=[] ∧
    linked 4 true (some article) {hurt with known:=day 8} []=[] ∧
    linked 4 true (some article) {hurt with source:={incident with id:=8}} []=[] := by
  repeat' first | apply And.intro | rfl

def epay (n : Nat) :=
  {pay n with time:=⟨3,1⟩,what:={(pay n).what with known:=⟨3,2⟩}}

theorem chronology :
    let a := linked 4 true (some article) hurt
    let b := fun n => (docket 4 true (some article) hurt [epay n]).map (·.2.unusedBefore)
    a [epay 10]=[⟨2,0,7⟩] ∧ a [epay 11]=[⟨2,0,7⟩] ∧
    a [epay 17]=[⟨2,0,7⟩] ∧ a [epay 19]=[⟨2,0,7⟩] ∧
    b 10=[0] ∧ b 11=[1] ∧ b 17=[7] ∧ b 19=[9] ∧
    a [{epay 3 with what:={(epay 3).what with transfer:=⟨9,10,20,.money 1,3⟩}}]=[⟨0,10,7⟩] ∧
    a [pay 11]=[⟨2,0,6⟩] ∧
    a [epay 11,pay 1]=[] ∧
    a [epay 11,{pay 1 with uid:=72,what:={(pay 1).what with transfer:=⟨11,10,20,.money 1,1⟩}}]=
      [⟨2,0,6⟩] ∧
    (docket 4 true (some article) hurt [pay 11] .earmarked).map (·.2.remaining)=[⟨2,0,7⟩] := by
  repeat' first | apply And.intro | rfl

theorem ordinary :
    issue 4 false none 19 []=[⟨0,20,0⟩] ∧ issue 4 true none 19 []=[⟨0,10,9⟩] ∧
    issue 3 true none 19 []=[⟨0,5,14⟩] ∧
    issue 4 true (some article) 19 []=[⟨2,10,7⟩] ∧
    issue 4 false (some article) 19 []=[⟨2,20,0⟩] ∧
    issue 3 true (some article) 19 []=[⟨1,5,13⟩] ∧
    issue 4 true (some bar) 19 []=[⟨0,10,9⟩,⟨2,0,17⟩] ∧
    issue 4 true (some article) 19 [pay 8]=[⟨2,2,7⟩] ∧
    issue 3 true (some article) 19 [pay 8]=[⟨1,5,13⟩] ∧
    issue 4 true (some article) 19 [pay 8,pay 8]=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.OneBreach
