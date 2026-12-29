import Dogma.AssumptionLanguage
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Assumption.Later
open Dogma.Secondary Dogma.Secondary.Means

def changed (b : Bond) (n : Person) (moment : Moment) :=
  Relation.mk (Cession.replace b .debtor n) b.debtor b.units moment .contract true



def supports (b : Bond) (s : Option Snapshot) :=
  s.all fun z =>
    match b.object with
    | .money _ => true
    | .thing _ => z.amounts.direct==0
    | _ => z.amounts.direct==0 && z.amounts.setoff==0

def seek (c : Life.Transfer.Clauses) (p : Life.Transfer.Priority) (v : Reading) (b : Bond) (n : Person)
    (moment due t : Moment) (h : History) (s : Option Snapshot) :=
  if Word.choose .context c p = some [.secondary] ∧ moment.through h.request.time=true ∧
      b.conduct=.doAct ∧ supports b s=true then
    assess v (changed b n moment) due t (Instant.visibleHistory h t) s else none

theorem path (c : Life.Transfer.Clauses) (p : Life.Transfer.Priority) (v : Reading) (b : Bond) (n : Person)
    (moment due t : Moment) (h : History) (s : Option Snapshot) (z : Assessment) :
    let a := changed b n moment
    seek c p v b n moment due t h s = some z ↔
      (Word.choose .context c p = some [.secondary] ∧ moment.through h.request.time=true ∧
        b.conduct=.doAct ∧ supports b s=true) ∧ Established .citation a t ∧ addressed a due t h.request=true ∧
      (∀ e, (Instant.visibleHistory h t).answer=some e → valid h.request e=true) ∧
      review v h.request.uid b.units 0 (schedule .receipt (Instant.visibleHistory h t) t) b.units t s = some z := by
  intro a
  unfold seek
  split
  · next e => rw [assess_iff]; simp only [e,true_and]; rfl
  · next e => simp [e]

theorem noDebit (c p v b n moment due t h s z)
    (ok : seek c p v b n moment due t h (some s)=some z)
    (other : ∀ i, b.object≠.money i) : s.amounts.direct=0 := by
  have q := ((path ..).mp ok).1.2.2.2
  cases g : b.object <;> simp [supports,g,Option.all] at q other <;> simp_all

theorem laterReply (c p v b n moment due t r e s) (g : e.time.through t=false) :
    seek c p v b n moment due t ⟨r,some e⟩ s = seek c p v b n moment due t ⟨r,none⟩ s := by
  simp [seek,Instant.visibleHistory,Option.filter,g]

theorem tooSoon (c p v b n moment due t h s) (g : moment.through h.request.time=false) :
    seek c p v b n moment due t h s = none := by simp [seek,g]

theorem shield (c : Life.Transfer.Clauses) (p : Life.Transfer.Priority) (v : Reading) (b : Bond)
    (n : Person) (moment due t : Moment) (h : History) (s : Snapshot) (z : Assessment)
    (ok : seek c p v b n moment due t h (some s) = some z)
    (full : schedule .receipt (Instant.visibleHistory h t) t ≤ union s.amounts) : z.maySeek=0 := by
  have k := (path _ _ _ _ _ _ _ _ _ _ _).mp ok
  obtain ⟨s',e,_,_,_,_,_,_,_,_,m⟩ := (review_iff ..).mp k.2.2.2.2
  cases e
  rw [m,(endpoints v _ _).2.1 full,Nat.min_zero]

namespace Trials
open Dogma.Secondary.Trials Dogma.Secondary.Means.Trials

def before : Bond := {debt 100 with debtor:=3}
def route (p : Life.Transfer.Priority) (x bank : Nat) (refusal := true) (overlap := 0) :=
  let a := changed before 2 ⟨1,0⟩
  let r := if refusal then some (reply 100 (some last)) else some (reply 0 (some last))
  seek ⟨true,true,false⟩ p .uncovered before 2 ⟨1,0⟩ due cut ⟨call,r⟩
    (quote a {} (other (passive x)) (account bank) cut overlap 3 100)

theorem gate :
    changed before 2 ⟨1,0⟩ = basic 100 ∧
    route .unresolved 40 0 = none ∧ route .releaseFirst 40 0 = none ∧
    route .subsidiaryFirst 40 0 = some ⟨100,100,40,60⟩ ∧
    route .subsidiaryFirst 100 0 = some ⟨100,100,100,0⟩ ∧
    route .subsidiaryFirst 0 100 = some ⟨100,100,100,0⟩ ∧
    route .subsidiaryFirst 40 70 true 10 = some ⟨100,100,100,0⟩ ∧
    route .subsidiaryFirst 40 0 false = some ⟨100,0,0,0⟩ := by
  repeat' first | apply And.intro | rfl

def whenChanged (atTime : Moment) (r : Option Answer) :=
  seek ⟨true,true,false⟩ .subsidiaryFirst .uncovered before 2 atTime due cut ⟨call,r⟩
    (some ⟨3,cut,100,⟨0,0,0⟩⟩)

theorem timeOfDemand :
    whenChanged ⟨2,1⟩ (some (reply 100 (some last)))=some ⟨100,100,0,100⟩ ∧
    whenChanged ⟨2,2⟩ (some (reply 100 (some last)))=none ∧
    whenChanged ⟨6,1⟩ (some (reply 100 (some last)))=none ∧
    whenChanged ⟨1,1⟩ (some (reply 101 (some ⟨8,1⟩) 7))=some ⟨100,100,0,100⟩ ∧
    whenChanged ⟨1,1⟩ (some (reply 101 (some last)))=none ∧
    whenChanged ⟨1,1⟩ (some (reply 0 (some last)))=some ⟨100,0,0,0⟩ ∧
    whenChanged ⟨1,1⟩ (some (reply 0 (some ⟨7,1⟩)))=some ⟨100,100,0,100⟩ := by
  repeat' first | apply And.intro | rfl

open Dogma.Secondary.Warning
theorem process :
    Warning.Trials.caseFile.obligation = changed before 2 ⟨1,0⟩ ∧
    Warning.Trials.scenario Warning.Trials.caseFile Warning.Trials.notified [] =
      some (some ⟨.recourse,3,2,40,100,true,30,70⟩) ∧
    Warning.Trials.scenario Warning.Trials.caseFile Warning.Trials.notified [Warning.Trials.summoned] =
      some (some ⟨.recourse,3,2,40,100,false,0,100⟩) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Assumption.Later

namespace Dogma.Assumption.Trials
open Obligations.DebtAssumption

def alternative (d n business : Nat) : Option (List Nat) := do
  let term := if n=1 then Clause.release else if n=2 then .subsidiary else .ordinary
  let a := pact .creditorAndIncoming none (business=1) term
  let .ok r := actual a (gathered a 2) d | none
  let result := match r.mode with
    | .originalOnly => 0 | .solidary => 1 | .replacement => 2 | .subsidiary => 3
  return [(r.mode != .replacement).toNat,(r.mode != .originalOnly).toNat,result,(r.finding== .notBusiness).toNat]

def decline (recipient d : Nat) :=
  let a := pact .creditorAndIncoming none true .release
  let f := {gathered a 2 with messages:=[⟨a.ref,.declineRelease,6,recipient,⟨3,0⟩,.received ⟨4,0⟩,⟨4,0⟩⟩]}
  (actual a f d).toOption.map (fun x => (x.mode,x.releaseDeclined))

theorem commercial :
    alternative 2 0 1=some [1,1,1,0] ∧ alternative 2 1 1=some [0,1,2,0] ∧
    alternative 2 2 1=some [1,1,3,0] ∧ alternative 2 0 0=some [1,0,0,1] ∧
    decline 1 3=some (.replacement,false) ∧ decline 1 4=some (.solidary,true) ∧
    decline 7 4=some (.replacement,false) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Trials
