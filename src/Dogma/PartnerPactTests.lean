import Dogma.PartnerPactRisk
import Dogma.CessionOutsiderTests
set_option autoImplicit false

namespace Dogma.Cession.Votes.PartnerPact.Tests
open Cession.Trials (m)
open Outsider.Tests (r contract people letter send)

def sign (x : Move) (p : Person) : Approval := ⟨x,p,x.date,false⟩



theorem no_fixed (x xs a) (v : Valid x xs a) (live : Active x a)
    (p q : Person) (i : p ∈ a.people) (j : q ∈ a.people) (d : p ≠ q) :
    ¬ ∃ g : Group, ∀ sig, alternative x xs a sig = some true ↔
      signedByAll x x.date sig g = true := by
  rintro ⟨g,h⟩
  have one (u : Person) (k : u ∈ a.people) : signedByAll x x.date [sign x u] g = true := by
    apply (h _).mp
    apply (alternative_exact ..).2.mpr
    exact ⟨v,.inl ⟨live,u,k,sign x u,by simp,rfl,rfl,by simp [sign,Moment.through]⟩⟩
  have empty : signedByAll x x.date [] g = true := by
    unfold signedByAll
    have left := one p i
    have right := one q j
    unfold signedByAll at left right
    cases e : voters x g with
    | none => simp [e,Option.any] at left
    | some ys =>
      simp [e,Option.any,List.all_eq_true,yes_iff,sign] at left right
      simp [Option.any,List.all_eq_true,yes]
      intro u k
      exact d ((left u k).1.trans (right u k).1.symm)
  have no := ((alternative_exact ..).2.mp ((h []).mpr empty)).2
  simp [Support,live,Assent] at no



theorem same_votes (x : Move) (s t : List Approval)
    (h : ∀ p, Assent x s p ↔ Assent x t p) (mode r' atTime c) (f : Facts) (b) :
    evaluate mode r' x atTime c {f with approvals := s} b =
    evaluate mode r' x atTime c {f with approvals := t} b := by
  have e (p) : yes x p x.date s = yes x p x.date t := by
    apply Bool.eq_iff_iff.mpr
    rw [vote_iff,vote_iff,h]
  have pol (g : Group) : poll x s mode g = poll x t mode g := by
    cases g with
    | joint xs a => cases a <;> cases mode <;> simp only [poll,alternative,original,e]
    | _ => cases mode <;> simp only [poll,partners,original,e]
  simp only [evaluate,pol,allowed,features,permission,partialOK,signedByAll,voters,Option.any,e]

theorem duplicate (x : Move) (s t : List Approval) (a : Approval)
    (mode r' atTime c) (f : Facts) (b) :
    evaluate mode r' x atTime c {f with approvals := s ++ a :: a :: t} b =
    evaluate mode r' x atTime c {f with approvals := s ++ a :: t} b := by
  apply same_votes
  intro p
  have mem (u : Approval) : u ∈ s ++ a :: a :: t ↔ u ∈ s ++ a :: t := by
    induction s with
    | nil => simp [or_assoc]
    | cons b s ih => simp [ih]
  simp only [Assent,mem]

def inside := {m with next := 8}
def accept := {contract with toParty := 8}
def team : List Person := [3,2,8]
def d2 := sign inside 2
def a8 := sign inside 8

def within (v : Reading) (s : List Approval) (c := accept) (xs := team) (t := m.date) :=
  evaluate (.partnership v) r inside t c {group := .partnership xs,approvals := s} Trials.plain


theorem internal :
    signedByAll inside m.date [d2,a8] (.partnership team) = false ∧
    within .byContract [d2,a8] = some true ∧ within .separate [d2,a8] = some true ∧
    within .byContract [d2] = some true ∧ within .separate [d2] = some false ∧
    within .byContract [a8] = some false ∧ within .separate [a8] = some false ∧
    within .byContract [d2] contract = some false ∧
    within .separate [d2,a8] {accept with willGive := false} = some false ∧
    within .byContract [d2,a8] {accept with willTake := false} = some false ∧
    within .byContract [d2] {accept with fromParty := 7} = some false ∧
    within .byContract [d2] accept [3,2,8,8] = none ∧
    within .separate [d2,a8] accept [2,8] = none ∧
    within .byContract [] accept [3,8] = some true ∧
    within .separate [] accept [3,8] = some false ∧
    within .separate [a8] accept [3,8] = some true := by
  repeat' first | apply And.intro | rfl

theorem inner_time :
    within .byContract [{d2 with date := ⟨5,0⟩}] = some true ∧
    within .byContract [d2] accept team ⟨5,0⟩ = some false ∧
    within .byContract [{d2 with date := ⟨5,2⟩}] accept team ⟨8,0⟩ = some false ∧
    within .separate [d2,{a8 with date := ⟨5,2⟩}] = some false ∧
    within .byContract [sign m 2] = some false ∧
    within .byContract [{d2 with transfer := {inside with id := 13}}] = some false ∧
    within .byContract [a8,a8] = some false ∧
    within .byContract [d2] accept [3,2,8,9] = some false ∧
    within .byContract [d2,sign inside 9] accept [3,2,8,9] = some true := by
  repeat' first | apply And.intro | rfl

theorem other_team :
    let y := {m with next := 7}
    let c := {contract with toParty := 7}
    let f : Facts := {group := .partnership people,approvals := [sign y 8]}
    evaluate (.partnership .byContract) r y m.date c f Trials.plain = some true ∧
    evaluate (.partnership .separate) r y m.date c f Trials.plain = some false ∧
    evaluate (.partnership .byContract) r y m.date c {f with essential := true}
      Trials.plain = some false ∧
    evaluate (.partnership .separate) r y m.date c
      {f with essential := true,approvals := [sign y 8,sign y 7,sign y 2]} Trials.plain = some true := by
  repeat' first | apply And.intro | rfl

def seven := {sign m 7 with date := ⟨5,0⟩}
def eight := sign m 8
def clause : Alternative := ⟨m.key,m.date,true,[7,8]⟩
def ask (s : List Approval) (a := clause) (xs := people) (f : Facts := {})
    (c := contract) (t := m.date) :=
  evaluate (.oneOf a) r m t c {f with group := .joint xs none,approvals := s} Trials.plain

theorem eitherVote :
    ask [] = some false ∧ ask [seven] = some true ∧ ask [eight] = some true ∧
    ask [seven,eight] = some true ∧ ask [seven,seven] = some true ∧
    ask [sign m 2,sign m 3,sign m 6,sign m 9] = some false ∧
    ask [sign m 9] {clause with people := [8,7,9]} [3,7,8,9,10] = some true ∧
    ask [sign m 10] {clause with people := [8,7,9]} [3,7,8,9,10] = some false ∧
    ask [eight] (clause.only 7) = some false ∧
    ask [seven] (clause.only 7) = some true ∧
    original m [seven] (.joint people (some clause.fixed)) = some false ∧
    original m [seven,eight] (.joint people (some clause.fixed)) = some true ∧
    original m [seven,seven] (.joint people none) = some false := by
  repeat' first | apply And.intro | rfl

theorem malformed :
    ask [seven,eight] {clause with people := []} = none ∧
    ask [seven] {clause with people := [7,7]} = none ∧
    ask [seven] {clause with people := [7,8,7]} = none ∧
    ask [seven] {clause with people := [7,9]} = none ∧
    ask [seven] {clause with people := [7,3]} = none ∧
    ask [seven] {clause with people := [7,2]} = none ∧
    ask [seven] {clause with people := [7,6]} = none ∧
    ask [seven] clause [3,7,8,7] = none ∧ ask [seven] clause [7,8] = none ∧
    ask [seven] clause [3,2,7,8] = none ∧ ask [seven] clause [3,6,7,8] = none ∧
    ask [seven] clause [3] = none ∧
    poll m [seven] (.oneOf clause) (.partnership people) = none ∧
    poll m [seven] (.oneOf clause) (.joint people (some clause.fixed)) = none ∧
    poll m [seven] (.partnership .byContract) (.joint people none) = none := by
  repeat' first | apply And.intro | rfl

theorem dates :
    ask [seven] {clause with since := ⟨5,2⟩} = some false ∧
    ask [seven,eight] {clause with since := ⟨5,2⟩} = some true ∧
    ask [seven] {clause with key := 9} = some false ∧
    ask [seven] {clause with effective := false} = some false ∧
    ask [seven,eight] {clause with effective := false,people := []} = some true ∧
    ask [{eight with date := ⟨5,2⟩}] clause people {} contract ⟨8,0⟩ = some false ∧
    ask [seven] clause people {} contract ⟨5,0⟩ = some false ∧
    ask [sign {m with next := 9} 7] = some false ∧
    ask [sign {m with id := 12} 7] = some false ∧
    ask [sign {m with date := ⟨5,0⟩} 8] = some false ∧
    ask [sign {m with deal := 42} 7] = some false ∧
    ask [sign {m with debtor := 4} 7] = some false := by
  repeat' first | apply And.intro | rfl

theorem independent :
    ask [seven] clause people {essential := true} = some false ∧
    ask [sign m 2] clause people {essential := true} = some false ∧
    ask [sign m 2,seven] clause people {essential := true} = some true ∧
    ask [sign m 2,seven] clause people {ban := true} = some false ∧
    ask [seven] clause people {} {contract with willTake := false} = some false ∧
    ask [seven] clause people {} {contract with willGive := false} = some false ∧
    ask [seven] clause people {} {contract with toParty := 8} = some false ∧
    ask [seven] clause people {} {contract with quantity := 101} = some false ∧
    evaluate (.oneOf clause) {r with char := .bodily} m m.date contract
      {approvals := [seven],group := .joint people none} Trials.plain = some false ∧
    evaluate (.oneOf clause) {r with b := {r.b with key := 77}} m m.date contract
      {approvals := [seven],group := .joint people none} Trials.plain = some false := by
  repeat' first | apply And.intro | rfl



theorem collision :
    let x := {m with next := 2}
    let c := {contract with toParty := 2}
    let s := [sign x 7,sign x 8]
    alternative x people clause s = some true ∧
    evaluate (.oneOf clause) r x x.date c {group := .joint people none,approvals := s}
      Trials.plain = some false ∧
    evaluate (.partnership .byContract) r x x.date c {group := .partnership team,approvals := s}
      Trials.plain = some false ∧
    partners {m with next := 3} team .byContract s = none ∧
    partners inside [3] .byContract [] = none := by
  repeat' first | apply And.intro | rfl

theorem impossible :
    ¬ ∃ g : Group, ∀ sig, alternative m people clause sig = some true ↔
      signedByAll m m.date sig g = true :=
  no_fixed m people clause ((alternative_exact m people clause []).1.mp rfl)
    ⟨rfl,rfl,rfl⟩ 7 8 (by decide) (by decide) (by decide)


def receipt (s : List Approval) (p n : Nat) (a := clause) := do
  let z ← transfer r m contract s people a
  let q : Plural.Active.Tape := ⟨[letter 6],[send 6 n]⟩
  let review : Moment := ⟨6,1⟩
  guard (Outsider.clearTape m q review)
  Plural.Active.Balance.check .fixed .all z q review p

theorem fullRisk :
    (transfer r m contract [eight] people clause).map (fun z => z.debt.file.group.holders.ids) =
      some [6,7,8] ∧
    transfer r m {contract with quantity := 99} [seven] people clause = none ∧
    receipt [seven] 8 99 = some (.ready 1 false (.only 6)) ∧
    receipt [eight] 7 61 = some (.ready 39 false (.only 6)) ∧
    receipt [eight] 6 100 = some .closed ∧
    receipt [eight] 7 100 = some .closed ∧
    receipt [eight] 8 100 = some .closed ∧
    receipt [seven] 3 100 = none ∧
    receipt [] 7 100 = none ∧
    receipt [seven] 7 100 {clause with people := [7,9]} = none ∧
    receipt [eight] 7 100 {clause with effective := false} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Votes.PartnerPact.Tests
