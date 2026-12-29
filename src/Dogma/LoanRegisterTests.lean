import Dogma.LoanRegister
import Dogma.LoanChecks

set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.Checks
open Receipt Trial

def f : File := ⟨start,.exactAmount,⟨.each,.always⟩,⟨1,6⟩⟩
def submit (i n u k amount t : Nat) : Entry :=
  let a : Address := ⟨8,i,20,10,⟨1,t⟩⟩
  ⟨pay i n u,⟨some (ask i u),some {paper with number:=k},true⟩,
    some ⟨a,none,false,some ⟨k,true,some amount⟩⟩⟩

def first40 := submit 2 40 2 6 40 3
def last40 := submit 3 40 4 6 40 5
def instead (who n t : Nat) : Entry :=
  ⟨pay 3 40 4,⟨some (ask 3 4),none,false⟩,some ⟨⟨8,3,20,who,⟨1,t⟩⟩,some n,false,none⟩⟩

def summary (r : Report) :=
  (r.duty.state.after.openAmount,r.duty.need.original,r.seen.signed,r.handed)

def outcome (a b : Entry) := (run f [] [a,b]).map fun xs => xs.map summary

theorem twoParts :
    (one f [] first40).map summary = some (40,true,true,some 6) ∧
    (one f [first40.paid] last40).map summary = some (0,true,true,some 6) ∧
    outcome first40 last40 = none ∧
    outcome first40 {last40 with answer:=none} = none ∧
    outcome first40 (instead 10 40 5) = some [(40,true,true,some 6),(0,false,true,none)] ∧
    outcome first40 (submit 3 40 4 7 40 5) = some [(40,true,true,some 6),(0,true,true,some 7)] ∧
    (money f [first40.paid] last40).map (fun x => x.after.openAmount) = some 0 := by
  repeat' first | apply And.intro | rfl

theorem noEndorsement :
    outcome (submit 2 40 2 6 80 3) last40 = none ∧
    outcome (submit 2 40 2 6 80 3) (instead 10 40 5) =
      some [(40,true,false,some 6),(0,false,true,none)] ∧
    outcome first40 (instead 11 40 5) = some [(40,true,true,some 6),(0,false,false,none)] ∧
    outcome first40 (instead 10 80 5) = some [(40,true,true,some 6),(0,false,false,none)] ∧
    outcome first40 (instead 10 40 7) = some [(40,true,true,some 6),(0,false,false,none)] ∧
    outcome (submit 2 40 2 6 40 4) (instead 10 40 5) = none ∧
    outcome (submit 2 40 2 6 40 5) (instead 10 40 6) = none ∧
    outcome {first40 with answer:=none} last40 =
      some [(40,true,false,none),(0,true,true,some 6)] := by
  repeat' first | apply And.intro | rfl

def oldCall := {last40 with papers := {last40.papers with request := first40.papers.request}}
def fresh := {f with deal := {start with terms:=some {stated with uid:=9}}}
def label (x : Entry) :=
  (one fresh [] x).map fun r => (r.duty.state.base.key,r.duty.additional.map fun a => a.duty.key)

theorem identifiers :
    label (submit 8 40 2 6 40 3) = some (8,some 17) ∧
    label first40 = some (8,some 11) ∧
    label (submit 9 40 2 6 40 3) = none ∧
    (one f [first40.paid] oldCall).map (fun r => r.duty.additional) = some none ∧
    (one {f with mode:=⟨.last,.always⟩} [] first40).map summary =
      some (40,false,true,some 6) ∧
    outcome first40 (submit 2 40 4 7 40 5) = none ∧
    outcome first40 (submit 3 41 4 7 41 5) = none := by
  repeat' first | apply And.intro | rfl

def mislabel (event debtor : Nat) (actual := true) : Entry :=
  {first40 with answer:=some ⟨⟨8,event,20,debtor,⟨1,3⟩⟩,none,false,some ⟨6,actual,some 40⟩⟩}

def record (e : Entry) :=
  (one f [] e).map fun r => (r.seen.signed,r.seen.original,r.handed,r.delivered)

theorem physical :
    record first40=some (true,true,some 6,some 6) ∧
    record (mislabel 92 10)=some (false,false,none,some 6) ∧
    record (mislabel 2 11)=some (false,false,none,none) ∧
    record (mislabel 2 10 false)=some (false,false,none,none) ∧
    record (submit 2 40 2 6 80 3)=some (false,true,some 6,some 6) ∧
    record (submit 2 40 2 6 40 7)=some (false,false,none,none) ∧
    record (submit 2 40 2 6 40 1)=some (false,false,none,none) := by
  repeat' first | apply And.intro | rfl

theorem continued :
    let bad := mislabel 92 10
    let quiet := {first40 with answer:=none}
    bad.paid=quiet.paid ∧
    run f [bad.paid] [last40]=none ∧ run f [quiet.paid] [last40]=none ∧
    continueFrom f [first40] [last40]=none ∧
    continueFrom f [bad] [last40]=none ∧
    continueFrom f [bad] [{last40 with answer:=none}]=none ∧
    (continueFrom f [quiet] [last40]).isSome=true ∧
    (continueFrom f [mislabel 2 10 false] [last40]).isSome=true ∧
    (continueFrom f [bad] [submit 3 40 4 7 40 5]).isSome=true ∧
    (continueFrom f [bad] [instead 10 40 5]).isSome=true ∧
    (money f [bad.paid] last40).map (fun x => x.after.openAmount)=some 0 := by
  dsimp only; repeat' first | apply And.intro | rfl

def switches (orig : Bool) :=
  {submit 3 40 4 7 40 5 with
    answer:=some ⟨⟨8,3,20,10,⟨1,5⟩⟩,none,false,some ⟨6,orig,some 40⟩⟩}

theorem reuse :
    (one f [first40.paid] (switches true)).map
      (fun r => (r.mentioned,r.claimed,r.delivered))=some (some 7,some 6,none) ∧
    continueFrom f [first40] [switches true]=none ∧
    continueFrom f [mislabel 92 10] [switches true]=none ∧
    (continueFrom f [first40] [switches false]).isSome=true ∧
    (money f [first40.paid] (switches true)).map (fun a => a.after.openAmount)=some 0 := by
  repeat' first | apply And.intro | rfl

def broad (orig : Option DebtPaper) (here : Bool) (m : Receipt.Mode) :=
  (review .exactAmount first ⟨none,orig,here⟩ m).map fun z =>
    let b := z.state.base
    (z.additional.isSome,z.need.original,z.need.lossMark,
      twoSided b.deal b.debtor b.creditor .performances (rolesOf first z),
      twoSided b.deal b.debtor b.creditor .allDuties (rolesOf first z))

theorem distinctRoles :
    broad (some paper) true f.mode=some (false,true,false,false,true) ∧
    broad (some paper) false f.mode=some (false,false,true,false,true) ∧
    broad (some paper) false ⟨.each,.onRequest⟩=some (false,false,false,false,false) ∧
    broad (some paper) true ⟨.last,.always⟩=some (false,false,false,false,false) ∧
    broad none true f.mode=some (false,false,false,false,false) := by
  repeat' first | apply And.intro | rfl

def responseAt (u : Nat) (requested : Bool) (act : Action) (event : Key) :=
  let g := {f with cut:=⟨1,u⟩}
  let e : Entry := ⟨pay 2 80 2,⟨if requested then some (ask 2 2) else none,some paper,true⟩,
    some ⟨⟨8,event,20,10,⟨1,4⟩⟩,none,false,some ⟨6,true,some 80⟩⟩⟩
  (one g [] e).map fun r =>
    let d : Denial := ⟨⟨8,2,20,10,⟨1,3⟩⟩,act⟩
    let s := scene (history g [] e) r.duty.state e.papers
    let a : Facts := ⟨s,true,some d,visible g.cut e,⟨primary,[],[],0,true,none⟩⟩
    (r.delivered,r.seen.signed,Receipt.late a g.mode .general,Receipt.late a g.mode .special)

theorem endsAtDelivery :
    responseAt 3 false .handBack 92=some (none,false,true,true) ∧
    responseAt 4 false .handBack 92=some (some 6,false,false,false) ∧
    responseAt 6 false .handBack 92=some (some 6,false,false,false) ∧
    responseAt 6 true .issue 92=some (some 6,false,true,true) ∧
    responseAt 6 true .issue 2=some (some 6,true,false,false) := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.Checks
