import Dogma.CompanyPayment
import Dogma.EventKeys
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Verification.Company

inductive Outcome where
  | outside
  | otherFacts
  | conflict
  | cases (mayWait : Bool) (rows : List Row)
  deriving DecidableEq, Repr

def evidenceKeys (g : Grant) (x : Item Delivery) (xs : List Notice) :=
  g.document :: x.uid :: xs.map (fun n => n.entry.uid)

def examine (g : Grant) (p : Presentation) (x : Item Delivery) (s : Moment)
    (xs : List Notice) :=
  if !ordinary g p then Outcome.outside
  else if !matchesPayment g p x s then .otherFacts
  else if !EventKeys.distinct (evidenceKeys g x xs) || p.authenticSignature==.conflict then .conflict
  else .cases (wait g p x.time xs) (answers g p x s)

theorem conclusions (g p x s xs w ys) :
    examine g p x s xs=.cases w ys ↔ Matched g p x s ∧
      EventKeys.Unique (evidenceKeys g x xs) ∧ p.authenticSignature≠.conflict ∧ wait g p x.time xs=w ∧ answers g p x s=ys := by
  by_cases h : Matched g p x s
  · cases u : EventKeys.distinct (evidenceKeys g x xs) <;>
      by_cases c : p.authenticSignature=.conflict <;>
      simp [examine,(ordinary_iff ..).mpr h.1,(matches_iff ..).mpr h,
        ← EventKeys.distinct_iff,h,c,u,and_assoc]
  have bad : matchesPayment g p x s=false := Bool.eq_false_iff.mpr (fun t => h ((matches_iff ..).mp t))
  cases m : ordinary g p <;> simp [examine,m,bad,h]

theorem nonempty (g p x s xs w ys) (h : examine g p x s xs=.cases w ys) : ys≠[] := by
  obtain ⟨m,_,c,_,rfl⟩ := (conclusions ..).mp h
  exact (possible _ _ _ _ m).mpr c

theorem ownNumber {g p x s xs w ys} (h : examine g p x s xs=.cases w ys)
    (n : Notice) (inFile : n∈xs) : n.entry.uid≠g.document ∧ n.entry.uid≠x.uid := by
  have u := ((conclusions ..).mp h).2.1
  have seen : n.entry.uid ∈ xs.map (fun z => z.entry.uid) := List.mem_map.mpr ⟨n,inFile,rfl⟩
  unfold evidenceKeys at u
  cases u with
  | add d t => cases t with
    | add k _ =>
      exact ⟨fun r => d (List.mem_cons_of_mem _ (r ▸ seen)), fun r => k (r ▸ seen)⟩

namespace Trials
def manager : Office := ⟨20,12,⟨1,0⟩,some ⟨3,0⟩⟩
def grant : Grant := ⟨35,20,true,false,true,Recipient.debt,99,12,⟨2,0⟩,
  [manager,⟨20,13,⟨3,0⟩,none⟩],some ⟨8,0⟩,true⟩
def paid : Item Delivery := ⟨71,3,⟨6,1⟩,⟨7,10,99,.money 1,60⟩⟩
def real := {paper with authenticSignature:=Evidence.yes}
def patent := {paper with authenticSignature:=Evidence.no}
def note (m : Method) : Notice := ⟨35,response 99 m⟩
def heard (p : Presentation) (g := grant) (x := paid) (xs := ([] : List Notice)) :=
  examine g p x ⟨8,9⟩ xs
def ok : Row := ⟨true,true,⟨60,40,0⟩⟩
def bad : Row := ⟨false,false,⟨0,100,0⟩⟩
def weak : Row := ⟨true,false,⟨0,100,0⟩⟩

theorem date :
    heard real=.cases true [ok] ∧ heard patent=.cases true [bad] ∧
    heard paper=.cases true [bad,ok] ∧
    heard {paper with authenticSignature:=.conflict}=.conflict ∧
    heard real {grant with signatory:=13}=.cases true [weak] ∧
    heard real {grant with signatory:=13,signed:=⟨3,0⟩}=.cases true [ok] ∧
    heard real {grant with signed:=⟨3,0⟩}=.cases true [weak] ∧
    heard {real with managerSigned:=false}=.cases false [weak] ∧
    heard real {grant with posts:=[{manager with firm:=21}]}=.cases true [weak] ∧
    heard real grant {paid with time:=⟨8,0⟩}=.cases false [weak] ∧
    heard real {grant with endVisible:=false} {paid with time:=⟨8,0⟩}=.cases true [weak] ∧
    heard real grant {paid with time:=⟨7,9⟩}=.cases true [ok] ∧
    outcome patent .valid ⟨4,2⟩=(true,true,none) ∧
    outcome patent .forged ⟨4,2⟩=(true,true,some ⟨0,100,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem delivery :
    heard real {grant with firm:=false}=.outside ∧
    heard real {grant with specialForm:=true}=.outside ∧
    heard real {grant with forReceipt:=false}=.outside ∧
    heard real {grant with creditor:=23}=.outside ∧
    heard real {grant with debt:={grant.debt with source:=11}}=.outside ∧
    heard real grant {paid with uid:=35}=.otherFacts ∧
    heard real grant {paid with time:=⟨4,1⟩}=.otherFacts ∧
    heard real grant {paid with what:={paid.what with giver:=31}}=.otherFacts ∧
    heard real grant {paid with what:={paid.what with recipient:=33}}=.otherFacts ∧
    heard real grant {paid with what:={paid.what with forKey:=19}}=.otherFacts ∧
    heard real grant {paid with what:={paid.what with units:=107}}=
      .cases true [⟨true,true,⟨100,0,7⟩⟩] := by
  repeat' first | apply And.intro | rfl

def numbered (n : Key) : Notice :=
  ⟨35,{response 99 .sealed with uid:=n,time:=⟨5,0⟩}⟩
theorem uniqueRecords :
    heard real grant paid [numbered 42] = .cases false [ok] ∧
    heard real grant paid [numbered 71] = .conflict ∧
    heard real grant paid [numbered 35] = .conflict ∧
    heard real grant paid [numbered 42,numbered 42] = .conflict ∧
    heard real grant paid [numbered 42,numbered 43] = .cases false [ok] := by
  repeat' first | apply And.intro | rfl

theorem verification :
    heard real grant paid [note .sealed]=.cases false [ok] ∧
    heard real grant paid [note .fromPrincipal]=.cases false [ok] ∧
    heard real grant paid [note .selfReport]=.cases true [ok] ∧
    heard real grant paid [{note .sealed with document:=36}]=.cases true [ok] ∧
    heard real grant paid [⟨35,{response 99 .sealed with time:=⟨6,2⟩}⟩]=.cases true [ok] ∧
    heard real grant paid [⟨35,response 98 .sealed⟩]=.cases true [ok] ∧
    heard {real with handedByPrincipal:=true}=.cases false [ok] ∧
    heard {real with agreementNames:=[99]}=.cases false [ok] ∧
    heard {real with lawException:=true}=.cases false [ok] ∧
    heard {real with ready:=false}=.cases false [ok] ∧
    heard patent grant paid [note .fromPrincipal]=.cases false [bad] := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Verification.Company
