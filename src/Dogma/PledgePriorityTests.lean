import Dogma.PledgePriorityReview
import Dogma.PledgeTrials

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Dogma.Personal.Transfer.Collateral.Priority.Tests

open Cession.Bundle




def file (kind : Link) (debt paid cover pool : Nat) (part : Option Nat := none) : File :=
  { base := {Trial.matter debt debt paid with cut := ⟨3,0⟩}
    paper := {term := {key := 9}, deal := 11, primaryKey := 7, holder := 1,
              kind := kind, since := ⟨1,0⟩, amount := some cover}
    provider := 3, lot := 21, assigned := part, pool := pool }

def request (f : File) (choice : Choice) (n := 1) : Act :=
  ⟨6,11,⟨2,3⟩,⟨f.target,⟨2,0,.doAct,.money 1,n⟩,choice⟩⟩

def subject (f : File) (choice : Choice) (n := 1) : Query :=
  {file := f, act := request f choice n}

def give (a : Act) (n := 1) : Waiver :=
  ⟨7,11,⟨2,2⟩,⟨1,2,a.what.target,a.uid,a.what.choice,n⟩⟩

def withRelease (q : Query) (w : Waiver) : Query :=
  {q with reading := .giveEffect, waiver := some w}

def reserve := Choice.reserve ⟨3,1⟩
def stay := Choice.stay ⟨3,1⟩
def lien := file .collateral 2 1 2 1
def second := file .guaranty 2 1 2 1
def plain := subject lien .parallel
def hold := subject lien reserve
def yielded := withRelease hold (give hold.act)

def results (q : Query) := (review q).map fun r =>
  (r.position.title.held,r.position.share,r.availability,r.concession,r.deferred)

def legacy (q : Query) : Finding :=
  inspect q.file.base q.file.scope .allClaims q.file.pool

def warning (q : Query) := !(warnings q).isEmpty



theorem sameCash :
    legacy plain = legacy hold ∧ legacy hold = legacy yielded ∧
    (legacy hold).sales = [⟨⟨1,1⟩,1,0,0⟩] ∧
    results plain = [(1,⟨1,1⟩,⟨1,1⟩,0,some 1)] ∧
    results hold = [(1,⟨1,1⟩,⟨1,0⟩,0,some 1)] ∧
    results yielded = [(1,⟨1,1⟩,⟨1,0⟩,1,some 0)] ∧
    warning plain = false ∧ warning hold = true ∧ warning yielded = true := by
  repeat' first | apply And.intro | rfl

theorem noCashTest :
    ¬ ∃ test : Finding → Bool, ∀ q : Query,
      q.file.paper.kind = .collateral → test (legacy q) = warning q := by
  rintro ⟨test,all⟩
  have h := (all plain rfl).symm.trans
    ((congrArg test sameCash.1).trans (all hold rfl))
  have impossible : false = true := h
  cases impossible



theorem noOldInput :
    ¬ ∃ test : Case → Scope → Test → Nat → Bool, ∀ q : Query,
      q.file.paper.kind = .collateral →
      test q.file.base q.file.scope .allClaims q.file.pool = warning q := by
  rintro ⟨test,all⟩
  have impossible : false = true := (all plain rfl).symm.trans (all hold rfl)
  cases impossible

def plan : Plan := ⟨11,⟨3,0⟩,⟨7,9,.collateral,3,21⟩,⟨1,0,.doAct,.money 1,1⟩⟩

theorem onePlan :
    (obstructed lien hold.act plan).length = 1 ∧
    obstructed lien plain.act plan = [] ∧
    obstructed lien hold.act {plan with target := {plan.target with lot := 22}} = [] ∧
    obstructed lien hold.act {plan with time := ⟨3,1⟩} = [] ∧
    obstructed lien hold.act {plan with claim := {plan.claim with byWhom := 2}} = [] ∧
    obstructed lien hold.act {plan with claim := {plan.claim with quantity := 2}} = [] := by
  repeat' first | apply And.intro | rfl



def unit := file .collateral 2 1 1 1 (some 1)
def paid := file .collateral 2 2 1 1 (some 1)

theorem unpaidOne :
    Trial.cash unit.base unit.scope 1 = [(0,0,1)] ∧
    Trial.cash unit.base unit.scope 1 .securedOnly = [(0,1,0)] ∧
    results (subject unit reserve) = [(1,⟨0,1⟩,⟨0,0⟩,0,some 1)] ∧
    warning (subject unit reserve) = false ∧
    Trial.cash paid.base paid.scope 1 = [(0,1,0)] ∧
    results (subject paid reserve) = [(0,⟨0,1⟩,⟨0,0⟩,0,some 0)] := by
  repeat' first | apply And.intro | rfl

theorem otherLimit :
    Rank.field .proportional .security ⟨1,1⟩ 1 = [⟨1,0⟩] ∧
    results (subject second reserve) = [(1,⟨1,1⟩,⟨1,0⟩,0,none)] ∧
    warning (subject second reserve) = true ∧
    warning (subject second .parallel) = false ∧
    results (subject {second with pool := 2} reserve) = [(1,⟨1,1⟩,⟨1,1⟩,0,none)] ∧
    warning (withRelease (subject second reserve) (give (request second reserve))) = true ∧
    positions {second with provider := 0} = [] ∧
    positions {second with paper := {second.paper with term := {key := 9,law := some .retain}}} = [] ∧
    positions {second with paper := {second.paper with kind := .lateInterest}} = [] := by
  repeat' first | apply And.intro | rfl



def large := file .collateral 3 1 3 3

theorem temporal :
    results (subject large reserve) = [(2,⟨2,1⟩,⟨2,2⟩,0,some 1)] ∧
    results (subject large stay) = [(2,⟨2,1⟩,⟨2,0⟩,0,some 1)] ∧
    results (subject large (.stay ⟨3,0⟩)) = [(2,⟨2,1⟩,⟨2,2⟩,0,some 1)] ∧
    warning (subject lien (.reserve ⟨3,0⟩)) = false ∧
    warning (subject {lien with pool := 0} stay) = false ∧
    review (subject lien (.stay ⟨2,3⟩)) = [] := by
  repeat' first | apply And.intro | rfl

def two := subject (file .collateral 3 2 3 2) reserve 2
def letter := give two.act

def queue (q : Query) := (review q).map fun r => (r.concession,r.deferred)



theorem waiverScope :
    queue {two with waiver := some letter} = [(0,some 2)] ∧
    queue (withRelease two letter) = [(1,some 1)] ∧
    queue (withRelease two (give two.act 3)) = [(2,some 0)] ∧
    queue (withRelease two {letter with time := two.act.time}) = [(0,some 2)] ∧
    queue (withRelease two {letter with time := ⟨3,0⟩}) = [(0,some 2)] ∧
    queue (withRelease two {letter with what := {letter.what with signer := 2}}) = [(0,some 2)] ∧
    queue (withRelease two {letter with what := {letter.what with request := 8}}) = [(0,some 2)] ∧
    queue (withRelease two {letter with what := {letter.what with choice := stay}}) = [(0,some 2)] ∧
    queue (withRelease two {letter with what := {letter.what with
      target := {two.file.target with instrument := 19}}}) = [(0,some 2)] ∧
    warning (withRelease two letter) = true := by
  repeat' first | apply And.intro | rfl

def different (t : Target) : Act :=
  {hold.act with what := {hold.act.what with target := t}}

def demand (d : Demand) : Act :=
  {hold.act with what := {hold.act.what with claim := d}}

theorem wrongAct :
    (positions lien).length = 1 ∧
    exercises lien {hold.act with time := ⟨2,0⟩} = [] ∧
    exercises lien {hold.act with time := ⟨2,1⟩} = [] ∧
    exercises lien {hold.act with time := ⟨3,1⟩} = [] ∧
    exercises lien {hold.act with uid := 5} = [] ∧
    exercises lien {hold.act with deal := 12} = [] ∧
    exercises lien (different {lien.target with debt := 8}) = [] ∧
    exercises lien (different {lien.target with provider := 4}) = [] ∧
    exercises lien (different {lien.target with instrument := 10}) = [] ∧
    exercises lien (different {lien.target with lot := 20}) = [] ∧
    exercises lien (different second.target) = [] ∧
    exercises lien (demand {hold.act.what.claim with against := 3}) = [] ∧
    exercises lien (demand {hold.act.what.claim with object := .money 2}) = [] ∧
    exercises lien (request lien reserve 0) = [] ∧
    exercises lien (request lien reserve 2) = [] := by
  repeat' first | apply And.intro | rfl

def unclear := {lien with base := {lien.base with
  clauses := [⟨100,.statute,.security,true,.unknown⟩]}}

theorem documentChecks :
    (titleOf unclear.base).isSome = true ∧ positions unclear = [] ∧
    positions (file .collateral 2 0 2 1) = [] ∧
    positions {lien with provider := 2} = [] ∧
    positions {lien with paper := {lien.paper with primaryKey := 8}} = [] ∧
    positions {lien with paper := {lien.paper with holder := 0}} = [] ∧
    positions {lien with paper := {lien.paper with amount := none}} = [] ∧
    positions {lien with paper := {lien.paper with since := ⟨2,2⟩}} = [] ∧
    positions {lien with paper := {lien.paper with ended := some ⟨3,0⟩}} = [] ∧
    positions (file .collateral 2 1 1 1 (some 0)) = [] ∧
    positions (file .collateral 2 1 1 1 (some 2)) = [] := by
  repeat' first | apply And.intro | rfl



def split := file .collateral 3 2 2 2

theorem cannotMix :
    (positions split).map Position.share = [⟨0,2⟩,⟨1,1⟩] ∧
    (obstacles split (request split stay)).map Position.share = [⟨1,1⟩] ∧
    (exercises split (request split stay 2)).map Position.share = [⟨0,2⟩] ∧
    obstacles split (request split stay 2) = [] ∧
    warning (subject {split with assigned := some 1} stay) = true ∧
    warning (subject {split with assigned := some 2} stay) = false := by
  repeat' first | apply And.intro | rfl



theorem noOtherInput (v : Rank.FreeRule) :
    ¬ ∃ test : Rank.FreeRule → Rank.Asset → Competition.Rights → Nat → Bool,
      ∀ c : Choice, test v .security ⟨1,1⟩ second.pool = warning (subject second c) := by
  rintro ⟨test,all⟩
  have impossible : false = true := (all .parallel).symm.trans (all reserve)
  cases impossible

def one : Position := ⟨made lien.base.payment,⟨1,1⟩⟩




theorem independent (h : Assessment) :
    one ∈ positions lien ∧ report yielded one ∈ warnings yielded ∧
    (report yielded one).deferred = some 0 ∧
    (report yielded one ∈ prohibited yielded h ↔ h yielded one = .yes) ∧
    assessed yielded (fun _ _ => .unknown) = [(report yielded one,.unknown)] ∧
    prohibited yielded (fun _ _ => .unknown) = [] ∧
    (report plain one ∈ prohibited plain h ↔ h plain one = .yes) ∧
    warnings plain = [] := by
  have e : exercises lien hold.act = [one] := rfl
  have y : review yielded = [report yielded one] := rfl
  have t : review plain = [report plain one] := rfl
  refine ⟨(List.mem_filter.mp (show one ∈ exercises lien hold.act by rw [e]; exact .head _)).1,
    ?_,rfl,?_,rfl,rfl,?_,rfl⟩
  · change report yielded one ∈ [report yielded one]
    exact .head _
  · rw [prohibited_iff]
    exact and_iff_right ((review_iff ..).mp (by rw [y]; exact .head _))
  · rw [prohibited_iff]
    exact and_iff_right ((review_iff ..).mp (by rw [t]; exact .head _))

end Dogma.Personal.Transfer.Collateral.Priority.Tests
