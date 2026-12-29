import Dogma.TwoDenials
import Dogma.PastMentionTests
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Denials
open Receipt Later Redress Redress.Cooperate

theorem originalBalance {clock v w c i r} (h : examine clock v w c i=some r) :
    Received r.account.original i.ledger.file.cut (i.ledger.entries.map Entry.paid) (total i.ledger.entries) ∧
    total i.ledger.entries + r.account.left=r.account.original.units := by
  obtain ⟨x,k,rfl⟩ := (examine_iff ..).mp h
  exact Ordered.money k.1 v

theorem stricter {v i x} (old : PastMention.inspect i=some x) (now : inspect v i=none) :
    ∃ o p, i.offer=some o ∧ o.protest=some p ∧ i.prior=none ∧
      ¬Directed (Portion.checked (tender i.ledger x o) (request i.ledger o p)).scene p.denial.address := by
  obtain ⟨tr,g⟩ := (PastMention.inspect_iff ..).mp old
  have bad : ¬Course v i x := by rw [←inspect_iff,now];simp
  cases u : i.offer with
  | none => exact (bad ⟨tr,by simp [u]⟩).elim
  | some o =>
    rcases g o u with old|⟨k,j⟩
    · exact (bad ⟨tr,by simp [u,old]⟩).elim
    have keep := j
    obtain ⟨_,p,_,m,_⟩ := keep
    refine ⟨o,p,rfl,m,k,fun d => bad ⟨tr,?_⟩⟩
    rintro a h
    obtain rfl := Option.some.inj (h.symm.trans u)
    exact .inr ⟨j,⟨p,m,d⟩,by simp [k]⟩

namespace Examples
open Ordered.Trials
open During.Tests (refusal ask trial)

def a : Entry := {a37 with answer:=some {(backAt 2 7 none) with separate:=some 37}}
def old := During.Tests.refusal 2 3 .issue
def story (n : Nat) (o := During.Tests.ask 5) (p := old) :=
  {During.Tests.trial o n a with prior:=some p}
def see (i : Input) (s := Scope.own) (w := Window.untilDenial) :=
  (Denials.examine w .atReceipt s .general i).map fun r =>
    (r.account.left,r.account.confirm,r.previous,r.fresh,r.protectedPart)
def span : Option Delay.Part := some ⟨37,100⟩
def answer := some (63,false,false,true,span)

theorem repaired :
    PastMention.inspect (story 7)=none ∧
    see (story 6)=some (63,true,true,true,span) ∧
    see (story 7)=answer ∧ see (story 7) .carry=answer ∧
    see (story 7) .own .withTender=some (63,false,false,false,none) ∧
    see (story 7 (During.Tests.ask 5) {old with lifted:=some (tm 7)})=answer ∧
    see {(story 7) with prior:=none}=answer := by
  repeat' first | apply And.intro | rfl

def outsider (k t : Nat) : Protest := ⟨⟨{fromK k t with sender:=21},.issue⟩,some 6,none⟩
def wrong := {(During.Tests.ask 5) with protest:=some (outsider 3 6)}
def hand := {(During.Tests.ask 5) with protest:=some (During.Tests.refusal 3 6 .handBack)}

theorem invalid :
    (PastMention.inspect {(story 7 wrong) with prior:=none}).isSome=true ∧
    see {(story 7 wrong) with prior:=none}=none ∧
    see (story 7 wrong)=none ∧ see (story 7 hand)=none ∧
    see (story 7 (During.Tests.ask 5) (outsider 2 3))=none ∧
    see (story 7 (During.Tests.ask 5) (During.Tests.refusal 3 3 .issue))=none ∧
    see (story 7 (During.Tests.ask 5) (During.Tests.refusal 2 6 .issue))=none ∧
    see (story 7 {During.Tests.ask 5 with ready:=false})=some (63,false,false,true,none) := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Denials
