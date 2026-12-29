import Dogma.CessionMailTrials
import Dogma.Distinct
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Dogma.Cession.Mail.Archive
open Obligations.ClaimTransfer
open Cession.Trials Mail.Trials Cession.Archive

def toNote (x : Letter) : Notice Key Person :=
  {deal:=x.about.id,right:=x.about.key,sender:=x.fromParty,addressedTo:=x.addressed,
   namedCreditor:=x.names,identifiesScope:=x.specific,form:=if x.written then .signedPaper else .oral,
   sent:=clock x.sent,delivery:=match x.reached with | some d => .received (clock d) | none => .notDelivered}



def attached (xs : List Move) (x : Letter) :=
  x.about.deal==m.deal && x.about.key==m.key && x.about.debtor==m.debtor &&
    decide (x.about ∈ m::xs)

inductive Timing where | onDispatch | onReceipt
  deriving DecidableEq, Repr

def pertinent (v : Timing) (xs : List Move) (x : Letter) :=
  attached xs x && (x.about.date.through x.sent || v==Timing.onReceipt)

def notices (v : Timing) (xs : List Move) (ns : List Letter) :=
  (ns.filter (pertinent v xs)).map toNote

def admitted (xs : List Move) (ns : List Letter) := notices .onDispatch xs ns

theorem inclusion (v xs ns q) : q ∈ notices v xs ns ↔
    ∃ x ∈ ns, x.about.deal=m.deal ∧ x.about.key=m.key ∧ x.about.debtor=m.debtor ∧
      x.about ∈ m::xs ∧ (x.about.date.through x.sent=true ∨ v=.onReceipt) ∧ toNote x=q := by
  simp [notices,pertinent,attached,List.mem_map,List.mem_filter,and_assoc]

theorem notice_iff (xs ns q) : q ∈ admitted xs ns ↔
    ∃ x ∈ ns, x.about.deal=m.deal ∧ x.about.key=m.key ∧ x.about.debtor=m.debtor ∧
      x.about ∈ m::xs ∧ x.about.date.through x.sent=true ∧ toNote x=q := by
  simp [admitted,inclusion]

def toRow (id who n day pos : Nat) : Entry Key (Posting Key Person Object) :=
  ⟨7,id,clock ⟨day,pos⟩,.pay ⟨2,who,.money 1,n,false⟩⟩

abbrev Row := Entry Key (Posting Key Person Object)
def follows (p : Move) : List Move → Bool
  | [] => true
  | x::xs => p.next==x.old && x.old != x.next && x.next != x.debtor &&
    p.date.earlier x.date && follows x xs

inductive Path : Move → List Move → Prop where
  | nil (p) : Path p []
  | cons {p x xs} (h : p.next=x.old) (k : x.old≠x.next) (u : x.next≠x.debtor)
      (d : p.date.earlier x.date=true) (rest : Path x xs) : Path p (x::xs)

theorem connected (p xs) : follows p xs=true ↔ Path p xs := by
  induction xs generalizing p with
  | nil => exact ⟨fun _ => .nil _,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [follows,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,ih]
    constructor
    · rintro ⟨⟨⟨⟨h,k⟩,u⟩,d⟩,w⟩;exact .cons h k u d w
    intro g;cases g with
    | cons h k u d w => exact ⟨⟨⟨⟨h,k⟩,u⟩,d⟩,w⟩



def appropriate (xs : List Move) (ps : List Row) :=
  follows m xs && xs.all (fun x => x.deal==m.deal && x.key==m.key && x.debtor==m.debtor) &&
    ps.all (fun x => x.right==m.key) &&
    Many.distinct (((m::xs).map Move.id) ++ ps.map Entry.id)

theorem intact (xs ps) : appropriate xs ps=true ↔
    Path m xs ∧ (∀ x ∈ xs, x.deal=m.deal ∧ x.key=m.key ∧ x.debtor=m.debtor) ∧
    (∀ p ∈ ps, p.right=m.key) ∧ Many.Distinct (((m::xs).map Move.id) ++ ps.map Entry.id) := by
  simp [appropriate,connected,List.all_eq_true,Many.distinct_iff,and_assoc]

def ledger (n : Nat) (ns : List Letter) (ps : List (Entry Key (Posting Key Person Object)))
    (xs : List Move := []) (v := Timing.onDispatch) :
    File Key Person Object :=
  {claim:=Cession.Archive.claim (Cession.Trials.claim n)
   opening:=clock ⟨1,0⟩
   completeThrough:=clock endDay
   proposal:=proposal m (.agreement true true)
   terms:={edition:=.book2016}
   notices:=notices v xs ns
   payments:=ps}

def series (n : Nat) (ns : List Letter) (xs : List Move)
    (ps : List Row := []) (v := Timing.onDispatch) : Option (Series Key Person Object) :=
  if appropriate xs ps then
    some {base:=ledger n ns ps xs v,
          subsequent:=xs.map (fun a => ⟨proposal a (.agreement true true),none⟩)}
  else none

theorem projected (n ns xs ps v s) : series n ns xs ps v=some s ↔
    appropriate xs ps=true ∧ s.base=ledger n ns ps xs v ∧
    s.subsequent=xs.map (fun a => ⟨proposal a (.agreement true true),none⟩) ∧ s.immediateLinks=[] := by
  cases s
  cases g : appropriate xs ps <;> simp [series,g,eq_comm]

def observe (current : Option (Series Key Person Object)) (t := endDay) := do
  let c ← current
  match c.atTime (clock t),c.adviceAt (clock t) with
  | .ok s,.ok a => some (s.account.holder,a.notifiedPayee,s.account.remaining,a.missing)
  | _,_ => none

def oldRun (ns : List Letter) := observe (series 100 ns [u,v] [toRow 30 7 40 10 2])
def once (ns : List Letter) := observe (series 100 ns [] [toRow 30 3 100 9 2])
def toCompare (ns : List Letter) :=
  (actual ns).map (fun z => (z.1,z.2.1,z.2.2.1,(gaps (inbox ns) endDay [m,u,v]).map (·.id)))

theorem compareChain :
    oldRun [y,x] = some (8,7,60,[]) ∧
    oldRun [y,x,latest 1] = some (8,8,100,[]) ∧
    oldRun [y,x,latest 3] = some (8,8,60,[]) ∧
    oldRun [y] = some (8,7,60,[11]) ∧
    oldRun [y,x] = toCompare [y,x] ∧
    oldRun [y,x,latest 1] = toCompare [y,x,latest 1] ∧
    oldRun [y,x,latest 3] = toCompare [y,x,latest 3] ∧
    oldRun [y] = toCompare [y] := by
  repeat' first | apply And.intro | rfl

theorem compareTime :
    once [x] = some (6,6,100,[]) ∧ once [letter m 3 9 3] = some (6,6,0,[]) ∧
    once [sentByNew] = some (6,6,100,[11]) ∧
    once [oral] = some (6,3,0,[]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.Archive
