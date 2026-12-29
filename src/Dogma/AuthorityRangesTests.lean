import Dogma.AuthorityRangesLiability
import Dogma.WaitingShareTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Dogma.Verification.CitizenWait.Share.Ranges.Tests
open Examples (file withSig letter moves pay bond atDay six seven eight)
open Company (Notice)
open Company.Hold (Step)
open Redress
open Redress.Delay (Part lateDebt)



def first := letter .fromPrincipal
def page : Sheet := [some ⟨60,70⟩,some ⟨80,90⟩]
def split : Reading := .portions .yes fun a => if a = first then page else []
def marked (xs : Sheet) : Reading := .portions .yes (fun _ => xs)
def waiting : Finding := ⟨⟨60,40,0⟩,moves,some false⟩
def ended : Finding := ⟨⟨60,40,0⟩,[],some true⟩
def clear : Finding := ⟨⟨60,40,0⟩,[],some false⟩
def interrupted : Finding := {waiting with delay := some true}
def pre : Moment := ⟨7,9⟩
def post : Moment := ⟨8,1⟩
def holes := [(69,eight),(79,eight),(80,eight)]
def view (r : Reading) (n : Nat) (t := eight) (f := file false) :=
  analyze r true f (pay 60) [] n true t


theorem onePaper (b : Bool) :
    (file false).notices = [first] ∧ first.entry.uid = 42 ∧ first.document = 35 ∧
    timeline split b (file false) (pay 60) [] holes =
      [(true,[some ended,some waiting,some ended])] ∧
    (Step.defer ∈ waiting.steps ∧ Step.defer ∉ ended.steps) ∧
    (Step.ask .sealed ∈ waiting.steps ∧ Step.ask .sealed ∉ ended.steps) ∧
    (Step.ask .fromPrincipal ∈ waiting.steps ∧ Step.ask .fromPrincipal ∉ ended.steps) ∧
    waiting.delay = some false ∧ ended.delay = some true := by
  cases b <;> repeat' first | apply And.intro | rfl | decide



theorem oldBoundary (v b a m c)
    (h : (true,[some a,some m,some c]) ∈ Scope.timeline v b (file false) (pay 60) [] holes)
    (mid : Step.defer ∈ m.steps) : Step.defer ∈ a.steps ∨ Step.defer ∈ c.steps := by
  rw [←legacyTimeline,timeline_iff] at h
  have atCut (n y) (lo : 60 ≤ n)
      (obs : analyze (legacy v) b (file false) (pay 60) [] n true eight = some y) :
      Step.defer ∈ y.steps ↔ ¬Hits (legacy v) n first := by
    have good : Reply (file false) eight first := (Scope.counts_iff ..).mp rfl
    have xs : (file false).notices = [first] := rfl
    rw [waiting_iff _ _ _ _ _ _ _ _ _ obs lo rfl rfl (by decide)]
    simp only [Confirmed,xs,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,good,and_true]
  simp only [holes,History,←analyze_iff] at h
  rw [atCut 69 a (by decide) h.2.1,atCut 80 c (by decide) h.2.2.2.1]
  rw [atCut 79 m (by decide) h.2.2.1] at mid
  by_cases left : Hits (legacy v) 69 first
  · right
    intro rightSide
    apply mid
    cases v with
    | whole => trivial
    | portions e d =>
      simp [Hits,legacy] at left rightSide ⊢
      obtain ⟨p,k,l,_⟩ := left
      obtain ⟨q,j,_,u⟩ := rightSide
      have eq := Option.some.inj (k.trans j.symm)
      subst q
      exact ⟨p,k,by omega,by omega⟩
  · exact .inl left

theorem strict (v b) :
    timeline split b (file false) (pay 60) [] holes ≠
    Scope.timeline v b (file false) (pay 60) [] holes := by
  intro same
  have mem : (true,[some ended,some waiting,some ended]) ∈
      Scope.timeline v b (file false) (pay 60) [] holes := by
    rw [←same,(onePaper b).2.2.2.1]
    exact .head _
  have impossible := oldBoundary _ _ _ _ _ mem (by decide)
  exact impossible.elim (by decide) (by decide)



def gaps : List Gap := [⟨seven,⟨7,2⟩⟩]
def cuts := [(59,⟨5,1⟩),(59,six),(60,six),(79,seven),(79,⟨7,1⟩),(79,⟨7,2⟩),
    (69,pre),(79,pre),(80,pre),(59,eight),(60,eight),(69,eight),(70,eight),
    (79,eight),(80,eight),(89,eight),(90,eight),(99,eight),(100,eight),(69,pre)]
def beforePay : Finding := ⟨⟨0,100,0⟩,moves,some false⟩

theorem history (org b : Bool) :
    let gap := if b then interrupted else waiting
    timeline split b (file org) (pay 60) gaps cuts =
    [(true,[some beforePay,some clear,some waiting,some gap,some gap,some waiting,
            some waiting,some waiting,some waiting,some clear,some ended,some ended,
            some waiting,some waiting,some ended,some ended,some waiting,some waiting,
            none,some waiting])] := by
  cases org <;> cases b <;> rfl

def across := [(59,seven),(69,eight),(79,eight),(80,eight),(59,seven)]
def owing : Finding := ⟨⟨0,100,0⟩,[],some true⟩

theorem signature :
    timeline split true (withSig false .unknown) (pay 60) [] across =
      [(false,[some beforePay,some owing,some beforePay,some owing,some beforePay]),
       (true,[some clear,some ended,some waiting,some ended,some clear])] ∧
    timeline split true (withSig false .conflict) (pay 60) [] across = [] ∧
    timeline split true (file false) (pay 100) [] holes =
      [(true,[some ⟨⟨100,0,0⟩,[],some false⟩,some ⟨⟨100,0,0⟩,[],some false⟩,
              some ⟨⟨100,0,0⟩,[],some false⟩])] := by
  repeat' first | apply And.intro | rfl



def adversary : Sheet := [some ⟨80,90⟩,some ⟨60,70⟩,some ⟨60,70⟩,some ⟨80,90⟩]
def overlapping : Sheet :=
  [some ⟨85,90⟩,some ⟨63,70⟩,some ⟨60,65⟩,some ⟨80,85⟩,some ⟨63,70⟩]

theorem repeatBlocks : Same (marked adversary) (marked page) := by
  apply byMembership
  intro _ x
  simp [adversary,page,or_assoc,or_comm,or_left_comm]

theorem intersections : Same (marked overlapping) (marked page) := by
  have eq (u : Nat) : Valid u overlapping ↔ Valid u page := by
    simp [Valid,overlapping,page]
    omega
  constructor
  · intro f t
    simp only [marked,Complete,eq]
  · intro n a
    have mem (xs : Sheet) (x : Option Part) :
        (∃ p : Part, some p ∈ x::xs ∧ p.lo ≤ n ∧ n < p.hi) ↔
        (∃ p : Part, some p = x ∧ p.lo ≤ n ∧ n < p.hi) ∨
        (∃ p : Part, some p ∈ xs ∧ p.lo ≤ n ∧ n < p.hi) := by
      simp only [List.mem_cons,or_and_right,exists_or]
    simp only [marked,Hits,overlapping,page,mem]
    simp
    omega

def volume (r : Reading) (t := eight) (f := file false) :=
  (inventory r f (pay 60) true t).map List.length

theorem measured :
    volume split pre = some 0 ∧ volume split = some 20 ∧
    volume (marked adversary) = some 20 ∧ volume (marked overlapping) = some 20 ∧
    volume (marked [some ⟨60,90⟩]) = some 30 ∧
    entire split (file false) (pay 60) true eight ⟨60,70⟩ = some true ∧
    entire split (file false) (pay 60) true eight ⟨60,90⟩ = some false ∧
    entire split (file false) (pay 60) true eight ⟨80,90⟩ = some true ∧
    entire split (file false) (pay 60) true eight ⟨60,60⟩ = none := by
  repeat' first | apply And.intro | rfl



def later := {letter .sealed with entry.uid := 43, entry.time := post}
def more := {file false with notices := [first,later]}
def both : Reading := .portions .yes fun a =>
  if a = first then page else if a = later then [some ⟨65,85⟩] else []

theorem laterReply :
    timeline both true more (pay 60) []
      [(79,eight),(79,post),(69,post),(80,post),(90,post),(79,eight)] =
      [(true,[some waiting,some ended,some ended,some ended,some waiting,some waiting])] ∧
    volume both eight more = some 20 ∧ volume both post more = some 30 ∧
    entire both more (pay 60) true post ⟨60,90⟩ = some true ∧
    entire both more (pay 60) true post ⟨60,100⟩ = some false := by
  repeat' first | apply And.intro | rfl




def incomplete := marked [some ⟨60,70⟩,none]
theorem unknowns :
    timeline incomplete true (file false) (pay 60) []
      [(69,pre),(79,pre),(69,eight),(79,eight),(80,eight)] =
        [(true,[some waiting,some waiting,none,none,none])] ∧
    volume incomplete = none ∧
    view (marked []) 79 = none ∧
    view (marked [some ⟨60,70⟩,some ⟨80,80⟩]) 69 = none ∧
    view (marked [some ⟨60,70⟩,some ⟨90,80⟩]) 79 = none ∧
    view (marked [some ⟨60,70⟩,some ⟨80,101⟩]) 69 = none ∧
    view (.portions .unknown (fun _ => page)) 79 = none ∧
    view (.portions .conflict (fun _ => page)) 79 = none ∧
    view (.portions .no (fun _ => page)) 79 = none ∧
    view split 79 eight more = some waiting ∧ view split 79 post more = none := by
  repeat' first | apply And.intro | rfl

def single (a : Notice) := {file false with notices := [a]}
def checkLetter (a : Notice) := view (marked page) 69 eight (single a)



theorem identity :
    checkLetter first = some ended ∧ checkLetter (letter .sealed) = some ended ∧
    checkLetter (letter .selfReport) = some waiting ∧
    checkLetter (letter .fromPrincipal 4) = some waiting ∧
    checkLetter {first with document := 36} = some waiting ∧
    checkLetter {first with entry.what.byWhom := 1} = some waiting ∧
    checkLetter {first with entry.what.addressedTo := 2} = some waiting ∧
    checkLetter {first with entry.what.forKey := 72} = some waiting ∧
    checkLetter {first with entry.deal := 82} = some waiting ∧
    checkLetter {first with entry.time := ⟨1,9⟩} = some waiting ∧
    view split 69 eight (single (letter .sealed)) = none ∧
    view split 69 eight (single (letter .selfReport)) = some waiting := by
  repeat' first | apply And.intro | rfl



theorem collisions :
    view split 79 eight {file false with notices := [first,first]} = none ∧
    view split 79 eight {file false with notices := [first,letter .selfReport]} = none ∧
    view split 79 eight (single {first with entry.uid := 35}) = none ∧
    timeline (marked page) true (file false) {pay 60 with uid := 42} []
      [(79,pre),(79,eight)] = [(true,[some waiting,none])] ∧
    view split 79 post {more with notices := [first,{later with entry.uid := 42}]} = none ∧
    analyze split true (file false) {pay 60 with what.recipient := 4} [] 79 true eight = none ∧
    analyze split true (file false) {pay 60 with deal := 82} [] 79 true eight = none := by
  repeat' first | apply And.intro | rfl

theorem channels :
    let f := file false
    let run := fun g => view split 79 eight g
    run f = some waiting ∧
    run {f with p.lawException := true} = some ended ∧
    run {f with p.handedByPrincipal := true} = some ended ∧
    run {f with p.agreementNames := [4,3]} = some ended ∧
    run {f with p.agreementNames := [4]} = some waiting ∧
    run {f with p.person := 4} = none ∧ run {f with p.identified := false} = none ∧
    run {f with p.handedByPrincipal := true,p.identified := false} = none ∧
    run {f with p.form := .notarial} = none ∧ run {f with personalSigned := false} = none ∧
    run {file true with p.managerSigned := false} = none ∧
    run {f with g.expires := some eight} = none ∧
    run {f with g.expires := some eight,g.endVisible := false} = some waiting ∧
    run {f with g.debt.source := 92} = none ∧
    run {f with calendar.debt.source := 92} = none := by
  intro f run
  repeat' first | apply And.intro | rfl



def oldPart (hi : Nat) : Scope.Reading := .portions .yes (fun _ => some (60,hi))



theorem audit65Mutation :
    let old := fun hi => Scope.timeline (oldPart hi) true (file false) (pay 60) [] holes
    let new := fun hi => timeline (legacy (oldPart hi)) true (file false) (pay 60) [] holes
    let qs := [(79,pre),(80,pre),(59,eight),(60,eight),(79,eight),(80,eight),(99,eight),(100,eight)]
    Scope.timeline (oldPart 80) true (file false) (pay 60) [] qs =
      [(true,[some waiting,some waiting,some clear,some ended,some ended,some waiting,
              some waiting,none])] ∧
    Scope.timeline (oldPart 79) true (file false) (pay 60) [] qs =
      [(true,[some waiting,some waiting,some clear,some ended,some waiting,some waiting,
              some waiting,none])] ∧
    old 80 = [(true,[some ended,some ended,some waiting])] ∧
    old 79 = [(true,[some ended,some waiting,some waiting])] ∧
    old 80 = new 80 ∧ old 79 = new 79 ∧
    view (legacy (oldPart 79)) 78 = some ended ∧
    view split 80 = some ended := by
  intro old new qs
  repeat' first | apply And.intro | rfl

def sealedAt (u : Moment) := single {letter .sealed with entry.time := u}



theorem wait57Mutation :
    let old := fun u => views true (sealedAt u) (pay 60) gaps 99 [seven,eight,post]
    let new := fun u => timeline .whole true (sealedAt u) (pay 60) gaps
      [(99,seven),(99,eight),(99,post)]
    views true (sealedAt eight) (pay 60) gaps 99 [seven,eight] =
      [(true,[some interrupted,some ended])] ∧
    views true (sealedAt post) (pay 60) gaps 99 [seven,eight] =
      [(true,[some interrupted,some waiting])] ∧
    old eight = [(true,[some interrupted,some ended,some ended])] ∧
    old post = [(true,[some interrupted,some waiting,some ended])] ∧
    old eight = new eight ∧ old post = new post ∧
    timeline (marked page) true (sealedAt post) (pay 60) gaps
      [(69,eight),(69,post),(79,post),(99,post)] =
      [(true,[some waiting,some ended,some waiting,some waiting])] := by
  intro old new
  repeat' first | apply And.intro | rfl



def careful : Fault.File :=
  ⟨⟨false,false,none,.unrelated,.general⟩,⟨bond,eight,.missing⟩,⟨eight,.yes⟩,none,
    ⟨⟨seven,.yes⟩,⟨eight,.yes⟩⟩,[],some eight⟩
def judgment := assess split true (file false) (pay 60) []
def decideAt (n : Nat) (a : Option Record) := judgment n true eight a
def proof69 : Option Record := some ⟨69,careful⟩

theorem distinction :
    let cal := (posted (file false) (pay 60) eight true).calendar
    lateDebt cal 69 eight = true ∧ lateDebt cal 79 eight = true ∧
    view split 69 = some ended ∧ view split 79 = some waiting ∧
    decideAt 79 none = some .noDelay ∧ decideAt 79 proof69 = some .noDelay ∧
    decideAt 69 none = some (.late none) ∧
    decideAt 69 proof69 = some (.late (some .diligent)) ∧ Fault.liable .diligent = .no ∧
    decideAt 69 (some ⟨69,{careful with review.allMeasures.fact := .no}⟩) =
      some (.late (some .burden)) ∧ Fault.liable .burden = .yes ∧
    decideAt 80 proof69 = some (.late none) ∧
    decideAt 69 (some ⟨69,{careful with breach.debt.key := 72}⟩) = some (.late none) ∧
    decideAt 69 (some ⟨69,{careful with breach.event := pre}⟩) = some (.late none) ∧
    assess incomplete true (file false) (pay 60) [] 69 true eight proof69 = none := by
  intro cal
  repeat' first | apply And.intro | rfl



theorem calendar :
    let laterDue := {file false with calendar.due := eight}
    let stop := {file false with calendar.barriers :=
      [⟨bond,⟨69,70⟩,eight,post,true,false⟩]}
    let c := (posted stop (pay 60) eight true).calendar
    view split 69 eight laterDue = some clear ∧ view split 69 post laterDue = some ended ∧
    view split 69 eight stop = some clear ∧ view split 69 post stop = some ended ∧
    Delay.late .sanctionsOnly c 69 eight = true ∧ Delay.late .exclusion c 69 eight = false ∧
    view split 80 eight stop = some ended := by
  intro laterDue stop c
  repeat' first | apply And.intro | rfl





def stranger := {letter .sealed 4 with entry.uid := 40,entry.time := seven}
def claim := {letter .selfReport with entry.uid := 41,entry.time := pre}
def challenge := {file false with notices := [stranger,claim,first,later]}
def disputed : Reading := .portions .yes fun a =>
  if a = first then overlapping else if a = later then [some ⟨70,80⟩,none]
  else [some ⟨60,100⟩]

theorem jointChallenge :
    timeline disputed true challenge (pay 60) gaps
      [(59,six),(79,seven),(69,pre),(79,pre),(80,pre),
       (69,eight),(79,eight),(80,eight),(79,post),(80,post),(79,eight)] =
    [(true,[some clear,some interrupted,some waiting,some waiting,some waiting,
            some ended,some waiting,some ended,none,none,some waiting])] ∧
    volume disputed eight challenge = some 20 ∧ volume disputed post challenge = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Verification.CitizenWait.Share.Ranges.Tests
