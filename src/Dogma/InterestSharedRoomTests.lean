import Dogma.InterestSharedRoomJournal




set_option autoImplicit false
namespace Dogma.FormerAccrual.SharedRoom.Tests
open Obligations.Surety (Receipt Component)
open Personal.Amend.FormerRate (Price Letter)

def ids : Personal.Amend.Chain.Parties := ⟨23,29,3,5,7⟩

def change (cut endDay pct limit : Nat) (e : Evidence) (risk harm : Bool) : File :=
  let next : Price := ⟨80,pct,11⟩
  let w : Letter := ⟨ids,⟨102,2,2⟩,next,e⟩
  {terms := ⟨⟨ids,⟨101,0,⟨80,25,endDay⟩⟩,cut,cut,limit,{},.final⟩,0,.before .both,.gross⟩
   edit := ⟨⟨ids,⟨102,2,next⟩,risk,harm,some w⟩,0,some 0⟩
   act := .mutual true true}

def term (cut : Nat) (e := Evidence.no) := change cut 10 25 150 e true true
def eachDay : Demand := {link := ids, amount := 20000, oldTiming := .atEnd, newTiming := .daily}
def byEnd : Demand := {eachDay with oldTiming := .daily, newTiming := .atEnd}

def showTerms (f : File) (d : Demand) :=
  (run f d []).map fun a =>
    (a.ground,a.debt.edition.key,a.basis.edition.key,a.left.face,a.available,a.grant)


theorem twoDates :
    showTerms (term 9) eachDay = [(.retained,102,101,18000,0,0)] ∧
    showTerms (term 10) eachDay = [(.retained,102,101,20000,20000,20000)] ∧
    showTerms (term 11) eachDay = [(.retained,102,101,22000,20000,20000)] := by
  exact ⟨rfl,rfl,rfl⟩


theorem sameCut :
    showTerms (term 9 .unknown) eachDay =
      [(.retained,102,101,18000,0,0),(.consent,102,102,18000,18000,18000)] ∧
    showTerms (term 9 .yes) eachDay = [(.consent,102,102,18000,18000,18000)] ∧
    debtor (term 9 .conflict) = some (term 9 .conflict).new ∧
    run (term 9 .conflict) eachDay [] = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩



theorem reverse :
    showTerms (term 10) byEnd = [(.retained,102,101,20000,0,0)] ∧
    showTerms (term 11) byEnd = [(.retained,102,101,22000,20000,20000)] ∧
    showTerms {term 9 .yes with act := .mutual true false} eachDay =
      [(.blocked,101,101,18000,0,0)] ∧
    showTerms {term 9 .yes with act := .mutual true false} byEnd =
      [(.blocked,101,101,18000,18000,18000)] ∧
    showTerms (change 9 11 25 150 .no true false) eachDay =
      [(.neutral,102,102,18000,18000,18000)] ∧
    showTerms (change 9 11 25 150 .no true true) eachDay =
      [(.retained,102,101,18000,0,0)] := by
  repeat' first | apply And.intro | rfl



def oldTerms (cut : Nat) (e : Evidence) (t : Timing) :=
  evaluate (term cut e) {request (term cut e) eachDay [] with timing := t}

theorem noSingleMode :
    (¬ ∃ t, oldTerms 9 .no t = run (term 9) eachDay [] ∧
      oldTerms 10 .no t = run (term 10) eachDay []) ∧
    (¬ ∃ t, oldTerms 9 .unknown t = run (term 9 .unknown) eachDay []) := by
  constructor
  · rintro ⟨t,h,k⟩
    cases t with
    | daily =>
      have u := congrArg (List.map Answer.grant) h
      change [18000] = [0] at u
      contradiction
    | atEnd =>
      have u := congrArg (List.map Answer.grant) k
      change [0] = [20000] at u
      contradiction
  · rintro ⟨t,h⟩
    have u := congrArg (List.map Answer.grant) h
    cases t with
    | daily => change [18000,18000] = [0,18000] at u; contradiction
    | atEnd => change [0,0] = [0,18000] at u; contradiction

def rate (limit := 22) (e := Evidence.no) (charge := 1) : File :=
  let f := change 11 11 30 limit e false false
  {f with terms := {f.terms with portion := .interest}
          originalExtra := {penalty := charge}
          revisedExtra := {penalty := charge}
          otherCover := fun k => decide (k = .penalty)}

def claim : Demand := {link := ids, amount := 22000, oldTiming := .atEnd, newTiming := .atEnd}
def line (pos : Nat) (part : Component) (n : Nat) (surety := true) (day := 11) :
    Item (Receipt Nat) :=
  ⟨200 + pos,ids.loan,⟨day,pos⟩,⟨ids.loan,day,part,n,if surety then some ids.security else none⟩⟩

def paid := line 1 .penalty 1
def deed : Obligations.Surety.Terms Nat Nat :=
  {id := ids.security, debtor := ids.debtor, creditor := ids.creditor, surety := ids.surety
   formation := .writtenAgreement, scope := .specified ids.loan, effectiveFrom := 0
   covers := covers rate, totalPaymentLimit := some (1000*rate.loan.cap)}

def view (f : File) (j : Journal) (d := claim) :=
  (run f d j).map fun a => (a.ground,a.left.face,a.left.free,a.available,a.grant)


theorem sharedLimit :
    priorEarned rate {} = 22000 ∧ revisedEarned rate {} = 25600 ∧
    deed.check = .ok () ∧
    deed.remainingLimit rate.loan.cut (entries rate [paid]) = some 21999 ∧
    run rate claim [paid] = [⟨.retained,rate.new,rate.old,⟨25600,21999⟩,21999,21999⟩] ∧
    view rate [line 1 .penalty 1 false] = [(.retained,25600,22000,22000,22000)] ∧
    view rate [line 1 .interest 1] = [(.retained,25599,21999,21999,21999)] ∧
    view (rate 23) [paid] = [(.retained,25600,22000,22000,22000)] := by
  repeat' first | apply And.intro | rfl



theorem exactly (n : Nat) :
    (∃ a ∈ run rate claim [paid], a.debt = rate.new ∧ a.basis = rate.old ∧ n ≤ a.grant) ↔
      n ≤ 21999 := by
  rw [sharedLimit.2.2.2.2.1]
  simp



theorem noEncoding (d p : Nat) :
    ¬ ∃ a ∈ evaluate rate {request rate claim [] with byDebtor := d, bySurety := p},
      a.ground = .retained ∧ a.left.face = 25600 ∧ a.grant = 21999 := by
  rintro ⟨a,h,g,b,k⟩
  have h₁ := ((evaluate_iff ..).mp h).2.2.2.1
  rw [g,b] at h₁
  change 25600 + d + p = 25600 at h₁
  have hd : d = 0 := by omega
  have hp : p = 0 := by omega
  subst d
  subst p
  change a ∈ [⟨.retained,rate.new,rate.old,⟨25600,22000⟩,22000,22000⟩] at h
  simp at h
  subst a
  contradiction




def together (u : Nat) : File :=
  {change u 10 25 18 .unknown true true with
    originalExtra := {penalty := 1}, revisedExtra := {penalty := 1}
    otherCover := fun k => decide (k = .penalty)}

theorem commonHistory :
    let j := [line 1 .penalty 1 true 9]
    view (together 9) j eachDay =
      [(.retained,18000,17999,0,0),(.consent,18000,17999,17999,17999)] ∧
    view (together 10) j eachDay =
      [(.retained,20000,17999,17999,17999),(.consent,20000,17999,17999,17999)] := by
  exact ⟨rfl,rfl⟩



theorem mixed :
    view rate [paid,line 2 .interest 3600 false] = [(.retained,22000,21999,21999,21999)] ∧
    view rate [paid,line 2 .interest 3599 false,line 3 .interest 1] =
      [(.retained,22000,21998,21998,21998)] ∧
    view rate [paid,line 2 .interest 21999] = [(.retained,3601,0,0,0)] ∧
    run rate claim [paid,line 2 .interest 22000] = [] ∧
    view (rate 22 .no 22001) [line 1 .penalty 22000] = [(.retained,25600,0,0,0)] ∧
    run (rate 22 .no 22001) claim [line 1 .penalty 22001] = [] := by
  repeat' first | apply And.intro | rfl

theorem requestBounds :
    view rate [paid] {claim with amount := 1} = [(.retained,25600,21999,21999,1)] ∧
    view rate [paid] {claim with capital := ⟨10,1⟩} = [(.retained,25570,21975,21975,21975)] ∧
    view rate [paid] {claim with source := .pact, reply := .pending} =
      [(.retained,25600,21999,0,0)] ∧
    view rate [paid] {claim with source := .pact, reply := .refused, direct := 3602} =
      [(.retained,25600,21999,21998,21998)] ∧
    run rate {claim with amount := 0} [paid] = [] ∧
    run rate {claim with link := {ids with creditor := 8}} [paid] = [] := by
  repeat' first | apply And.intro | rfl



def changedPenalty := {rate 22 .unknown with originalExtra := {}}
def outside := {rate with otherCover := fun _ => false}

theorem oneBranch :
    grounds changedPenalty = [.retained,.consent] ∧
    view changedPenalty [paid] = [(.consent,25600,21999,21999,21999)] ∧
    view changedPenalty [line 1 .penalty 1 false] =
      [(.retained,25600,22000,22000,22000),(.consent,25600,22000,22000,22000)] ∧
    run outside claim [paid] = [] ∧
    view outside [line 1 .penalty 1 false] = [(.retained,25600,22000,22000,22000)] ∧
    run rate claim [paid,line 2 .penalty 1 false] = [] := by
  repeat' first | apply And.intro | rfl

def extra : Extra := {penalty := 1, loss := 4, costs := 3}
def several : File :=
  {rate with originalExtra := extra, revisedExtra := extra, otherCover := fun _ => true}


theorem threeArticles :
    view several [paid,line 2 .damages 3,line 3 .courtCosts 2] =
      [(.retained,25600,21994,21994,21994)] ∧
    run several claim [line 1 .damages 4] = [] ∧
    run several claim [line 1 .courtCosts 4 false] = [] := by
  exact ⟨rfl,rfl,rfl⟩



theorem tampering :
    run rate claim [paid,{line 2 .interest 1 with uid := paid.uid}] = [] ∧
    run rate claim [line 2 .interest 1,paid] = [] ∧
    run rate claim [{paid with uid := 102}] = [] ∧
    run rate claim [{paid with deal := 24}] = [] ∧
    run rate claim [{paid with what := {paid.what with debt := 24}}] = [] ∧
    run rate claim [{paid with what := {paid.what with under := some 30}}] = [] ∧
    run rate claim [{paid with what := {paid.what with day := 10}}] = [] ∧
    run rate claim [line 1 .penalty 0] = [] ∧
    run rate claim [line 1 .principal 1 false] = [] ∧
    run rate claim [line 1 .penalty 2] = [] ∧
    run rate claim [line 1 .interest 25601 false] = [] ∧
    view rate [line 1 .penalty 1 true 12] = [(.retained,25600,22000,22000,22000)] := by
  repeat' first | apply And.intro | rfl

end Dogma.FormerAccrual.SharedRoom.Tests
