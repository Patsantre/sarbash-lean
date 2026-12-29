import Dogma.PlantOrdersAccount
import Dogma.ShiftAgendaTests

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Dogma.Injury.Preparation.PlantOrders.Tests
open Redress.Fault.Trials (day)
open Shift.Tests (duringOrder duringPact duringAct duringNote extended lateList lateFinding
  own rented order pact lathe facts leaseNote skillNote cargo due seen newSale)
open Production.Supply (atDate)




def broken := {duringOrder with equipment := [own,{rented with operable := false}]}
def start : Moment := ⟨3,2⟩
def first : Sheet := ⟨⟨41,1,duringPact⟩,71,51,some start,5,none⟩
def notice (s : Sheet) (n : Note) (t : Moment) : Notice :=
  ⟨s.paper,s.resource,start,t,n⟩
def filed := notice first duringNote seen
def single : Book := ⟨duringOrder,extended,[first],[filed]⟩
def terms : Budget := ⟨3,15⟩
def market : Market := ⟨2,130,35⟩
def input (b : Book) : Input := ⟨b,terms,market,[⟨1,4,0⟩,⟨0,90,5⟩]⟩
def left : Plan := ⟨.via first,.off⟩
def right : Plan := ⟨.off,.via first⟩

theorem plant77 :
    Shift.assess extended duringOrder lateList lateFinding = some ([duringNote],some 30) ∧
    atDate broken = none ∧ Shift.deeds broken = [] ∧
    check single = true ∧ check {single with order := broken} = true ∧
    enabled single .actual first = true ∧
    enabled {single with order := broken} .actual first = false ∧
    (account (input single) left).lost = 30 ∧
    plans {single with order := broken} .actual terms = [idle] := by
  repeat' first | apply And.intro | rfl



def stage (t : Moment) := atCuts single t seen
def receipt (t : Moment) := {single with notices := [{filed with filed := t}]}
def late : Moment := ⟨7,1⟩
def unstarted := {first with started := none}
def bare := {single with sheets := [unstarted]}

theorem cutActions :
    check (stage ⟨3,1⟩) = true ∧ check (stage start) = true ∧
    plans (stage ⟨3,1⟩) .actual terms = [idle] ∧
    plans (stage start) .actual terms = [idle,right,left] ∧
    plans (stage ⟨3,3⟩) .documented terms = [idle,right,left] ∧
    check bare = true ∧ told bare unstarted start = true ∧
    plans bare .actual terms = [idle] ∧ plans bare .documented terms = [idle] ∧
    enabled single .actual {first with started := some (day 4)} = true ∧
    enabled single .actual {first with started := some ⟨4,1⟩} = false := by
  repeat' first | apply And.intro | rfl

theorem cutNews :
    check (receipt late) = true ∧
    plans (receipt late) .actual terms = [idle,right,left] ∧
    plans (receipt late) .documented terms = [idle] ∧
    plans single .documented terms = [idle,right,left] ∧
    plans (atCuts (receipt late) (day 4) late) .documented terms = [idle,right,left] ∧
    (account (input (receipt late)) left).lost = 30 ∧
    (account (input (receipt late)) left).backed = none ∧
    (account (input single) left).backed = some true ∧
    plans {single with notices := []} .actual terms = [idle,right,left] ∧
    plans {single with notices := [filed,filed]} .documented terms = [idle,right,left] := by
  repeat' first | apply And.intro | rfl

def equalPacts := {duringOrder with pact := [duringPact,duringPact]}
def twin := Plant.record equalPacts duringPact 53
def oldTwin : Note := ⟨twin,day 5,.neutral,[104]⟩
def two (n : Note) := {extended with actions := [duringAct,twin], notes := [duringNote,n]}
def second : Sheet := ⟨⟨42,1,duringPact⟩,72,53,some start,7,none⟩
def positive := {oldTwin with effect := .supports}
def pair (s : Sheet) (n : Note) : Book :=
  ⟨equalPacts,two n,[first,s],[filed,notice s n seen]⟩
def both := pair second positive
def duplicate := {first with uid := 53}
def sameResource := {duplicate with paper := second.paper}
def double : Plan := ⟨.via first,.via second⟩
def fewer (b : Book) := (plans b .documented terms).map capacity



theorem equalDocuments :
    Shift.assess (two oldTwin) equalPacts [⟨51,duringPact⟩,⟨53,duringPact⟩]
      [⟨duringPact,duringNote⟩,⟨duringPact,oldTwin⟩] = none ∧
    check (pair second oldTwin) = true ∧ check both = true ∧
    (plans (pair second oldTwin) .actual terms).map capacity = [0,1,1,1,2,1,2] ∧
    fewer (pair second oldTwin) = [0,1,1] ∧
    fewer both = [0,1,1,1,2,1,2] ∧
    check (pair duplicate positive) = true ∧ fewer (pair duplicate positive) = [0,1,1,1,1] ∧
    check (pair sameResource positive) = true ∧ fewer (pair sameResource positive) = [0,1,1,1,1] := by
  repeat' first | apply And.intro | rfl



def otherText := {first.paper with terms := {duringPact with expires := day 7}}
theorem substitutions :
    check {both with sheets := [first]} = false ∧
    check (pair {duplicate with paper := {first.paper with revision := 2}} positive) = false ∧
    check (pair {second with uid := 51} positive) = false ∧
    check (pair {second with resource := first.resource} positive) = false ∧
    Plant.record duringOrder otherText.terms 51 = duringAct ∧
    told {single with notices := [{filed with paper := otherText}]} first start = false ∧
    told {single with notices := [{filed with paper := {first.paper with revision := 2}}]}
      first start = false ∧
    told {single with notices := [{filed with resource := 72}]} first start = false ∧
    told {single with notices := [{filed with claimed := day 4}]} first start = false ∧
    solve (input {single with file := {extended with notes := []}}) .actual = [] := by
  repeat' first | apply And.intro | rfl

def lot := input both
def total := account lot double
def low : Budget := {terms with limit := 14}
def cheap := account lot left

theorem expenses :
    (plans both .documented low).map capacity = [0,1,1,1,1] ∧
    total.spend = 15 ∧ output total = 2 ∧ total.trade = ⟨260,50,70,10⟩ ∧
    total.lost = 150 ∧ cheap.lost = 30 ∧ total.backed = some true ∧
    (account {lot with main := {market with demand := 1}} double).lost = 20 ∧
    (account {lot with main := {market with demand := 1}} left).lost = 30 ∧
    (account {lot with main := {market with demand := 0}} double).lost = 0 ∧
    (account {lot with main := {market with demand := 0}} double).notes = [duringNote,positive] ∧
    atDate {equalPacts with ordinary := total.trade} = some 150 := by
  repeat' first | apply And.intro | rfl

theorem witness : Compatible lot .documented total := by
  refine ⟨(check_iff _).mp rfl,double,(plans_iff ..).mp ?_,(account_iff ..).mp rfl⟩
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem maximum (a : Answer) (h : Compatible lot .documented a) : a.lost ≤ 150 := by
  have k := (sharp lot .documented Answer.lost witness.1).2 a h
  exact k




theorem mixed :
    (account (input single) left).left = 1 ∧ (account (input single) right).right = 1 ∧
    (plans single .actual terms).map capacity = [0,1,1] ∧
    (plans both .documented terms).map (charge terms) = [0,5,7,5,15,7,15] ∧
    {total with spend := cheap.spend} ∉ solve lot .documented ∧
    {total with lost := cheap.lost} ∉ solve lot .documented ∧
    {total with worlds := cheap.worlds} ∉ solve lot .documented := by
  repeat' first | apply And.intro | rfl | decide




def raw : Sheet := ⟨⟨44,1,pact⟩,81,51,some due,5,none⟩
def rawNote : Notice := ⟨raw.paper,81,due,seen,leaseNote⟩
def loss : Book := ⟨order,facts,[raw],[rawNote]⟩
def changed := {order with ordinary := {order.ordinary with actualCosts := 9}}
def runOne : Plan := ⟨.via raw,.off⟩
def changedBook := {loss with order := changed}
theorem loss08 :
    atDate order = some 30 ∧ atDate changed = some 29 ∧
    check changedBook = true ∧
    plans changedBook .documented terms = [idle,⟨.off,.via raw⟩,runOne] ∧
    (account (input loss) runOne).lost = 30 ∧
    (account (input changedBook) runOne).lost = 29 ∧
    (account (input {loss with order := {changed with ordinary := ⟨999,0,70,9⟩}}) runOne).lost = 29 ∧
    check {loss with file := {facts with notes := [leaseNote]}} = false ∧
    check {loss with file := {facts with notes := [skillNote]}} = false ∧
    check {loss with order := {order with delivery := [{cargo with time := due}]}} = false := by
  repeat' first | apply And.intro | rfl


def withBase := {order with equipment := [lathe,{lathe with holder := 5}]}
def setup (fee : Nat) := {raw with fee := fee}
def sale (fee : Nat) : Input :=
  ⟨{loss with order := withBase,sheets := [setup fee]},⟨0,5⟩,⟨2,3,5⟩,[]⟩
def combined (fee : Nat) : Plan := ⟨.own,.via (setup fee)⟩
def result (fee : Nat) := account (sale fee) (combined fee)

theorem chance :
    check (sale 0).book = true ∧ check (sale 1).book = true ∧
    (result 0).worlds = [newSale] ∧
    (result 1).worlds = [{newSale with outlay := 1}] ∧
    (result 0).backed = some true ∧ (result 1).backed = some false ∧
    (result 0).lost = 0 ∧ (result 1).lost = 0 ∧
    (result 1).notes = [leaseNote,skillNote] := by
  repeat' first | apply And.intro | rfl

theorem noPreparation :
    let b : Book := ⟨{withBase with pact := []},{facts with actions := [],notes := []},[],[]⟩
    check b = true ∧ plans b .actual terms = [idle,⟨.off,.own⟩,⟨.own,.off⟩] ∧
    (account (input b) ⟨.own,.off⟩).lost = 35 ∧
    (account (input b) ⟨.own,.off⟩).backed = none := by
  repeat' first | apply And.intro | rfl


def thin := {lot with main := {market with demand := 1}}



theorem incompatibleMaxima :
    Compatible thin .documented (account thin left) ∧ foregone (account thin left) = 30 ∧
    Compatible thin .documented (account thin double) ∧
    Targets 1 1 15 20 20 1 (account thin double) ∧
    ¬ ∃ a, Compatible thin .documented a ∧ Targets 1 1 15 21 0 0 a := by
  refine ⟨⟨witness.1,left,(plans_iff ..).mp ?_,(account_iff ..).mp rfl⟩,rfl,
    ⟨witness.1,double,(plans_iff ..).mp ?_,(account_iff ..).mp rfl⟩,?_,?_⟩
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  · exact ⟨rfl,rfl,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  rw [boundary]
  rintro ⟨_,_,_,_,h,_⟩
  change 21 ≤ 20 at h
  omega



def deficit := input {bare with order := {duringOrder with ordinary := ⟨130,40,0,45⟩}}
theorem deficitTest :
    Compatible deficit .actual (account deficit idle) ∧
    (account deficit idle).lost = 10 ∧ foregone (account deficit idle) = 0 := by
  exact ⟨⟨(check_iff _).mp rfl,idle,(plans_iff ..).mp (idle_mem ..),
    (account_iff ..).mp rfl⟩,rfl,rfl⟩





def team := Shift.Tests.staff
def reserve := {team with uid := 54}
def assigned (other : Action) : Book :=
  {both with
   file := {both.file with
     actions := [duringAct,twin,team,reserve]
     notes := [duringNote,positive,skillNote,⟨reserve,day 5,.neutral,[105]⟩]}
   sheets := [{first with crew := some team},{second with crew := some other}]}

theorem crews :
    check (assigned team) = true ∧ check (assigned reserve) = true ∧
    fewer (assigned team) = [0,1,1,1,1] ∧
    fewer (assigned reserve) = [0,1,1,1,2,1,2] ∧
    reported (pair second oldTwin) second start = true ∧
    told (pair second oldTwin) second start = false ∧
    reported bare unstarted start = true ∧
    enabled bare .actual unstarted = false := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Preparation.PlantOrders.Tests
