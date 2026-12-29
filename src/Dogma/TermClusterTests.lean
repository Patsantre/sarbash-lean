import Dogma.TermClusterRights

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Conditions.Relation.TermCluster.Tests

open Cluster (Layout Result)



def fee : Bond := ⟨51,71,6,.agreement,31,42,.doAct,.money 1,30⟩
def balance := {fee with key := 52, units := 70}
def job : Bond := ⟨53,71,6,.agreement,42,31,.doAct,.work 4,1⟩
def foreign := {balance with deal := 72}
def x : Layout := ⟨fee,[fee,foreign,balance,job],0⟩
def part : Term := ⟨71,⟨1,0⟩,.invoice 42 31 52,.endRight,true,true⟩
def whole := entire part true true
def both : Annex := ⟨[52],none⟩
def mixed : Annex := ⟨[],some (52,50)⟩
def smaller := {balance with units := 50}
def firstBill : Item Incident := ⟨102,71,⟨2,3⟩,.invoice 42 31 51⟩
def bill : Item Incident := ⟨103,71,⟨2,6⟩,.invoice 42 31 52⟩
def last : Moment := ⟨3,0⟩
def watch : Watch := ⟨[firstBill,bill],last,bill.time,.yes,true⟩
def earlier := {watch with now := ⟨2,5⟩}
def later := {watch with now := last}
def sheet : Cluster.Text :=
  ⟨fee,[fee,balance,job],none,71,⟨1,0⟩,.invoice 42 31 52,.endRight,last,true⟩
def doc : File := ⟨.yes,[((31,sheet),both),((42,sheet),both)]⟩
def allDoc := signed x whole watch plain
def initial : Result := ⟨none,some fee,[balance,job],none⟩
def afterPart : Result := ⟨some (.act bill),none,[job],none⟩
def afterAll : Result := ⟨some (.act bill),none,[],none⟩

theorem boundary :
    run .commentary x part earlier both doc = some initial ∧
    run .commentary x whole earlier plain allDoc = some initial ∧
    run .commentary x part watch both doc = some afterPart ∧
    run .commentary x whole watch plain allDoc = some afterAll ∧
    run .commentary x part later both doc = some afterPart ∧
    run .commentary x whole later plain allDoc = some afterAll ∧
    afterPart.book x 71 = [job,foreign] ∧ afterAll.book x 71 = [foreign] := by decide

theorem exactAnswers (r : Result) :
    ((Admissible .commentary x part watch both doc ∧ Outcome x part watch both r) ↔
      r = afterPart) ∧
    ((Admissible .commentary x whole watch plain allDoc ∧ Outcome x whole watch plain r) ↔
      r = afterAll) := by
  rw [← run_iff, ← run_iff, boundary.2.2.1, boundary.2.2.2.1,
      Option.some.injEq, Option.some.injEq]
  exact ⟨eq_comm,eq_comm⟩

theorem work (q : Demand) :
    holds .commentary x part watch both doc ⟨71,53,q⟩ = some true ↔
    q = ⟨31,42,.doAct,.work 4,1⟩ := by
  rw [holds,boundary.2.2.1]
  simp [afterPart, Result.localRows, List.any_eq_true, exact_request, job, Bond.answer]
  exact eq_comm

def ask (b : Bond) : Outstanding.Request := ⟨b.deal,b.key,b.answer⟩

theorem claims :
    holds .commentary x part watch both doc (ask fee) = some false ∧
    holds .commentary x part watch both doc (ask balance) = some false ∧
    holds .commentary x part watch both doc (ask job) = some true ∧
    holds .commentary x whole watch plain allDoc (ask job) = some false ∧
    holds .commentary x part watch both doc (ask foreign) = some false ∧
    holds .commentary x part watch both doc (ask {job with creditor := 42}) = some false ∧
    holds .commentary x part watch both doc (ask {job with debtor := 31}) = some false := by decide



theorem impossibleOld (v : Source) (y : Layout) (a : Term) (w : Watch) (r : Result)
    (same : y.opening = x.opening) (deal : a.deal = 71) (h : Cluster.run v y a w = some r) :
    r.localRows ≠ [job] := by
  intro eq
  have live : ∃ c, c ∈ r.localRows := ⟨job,by simp [eq]⟩
  have rows : Cluster.localRows y a.deal = [fee,balance,job] := by
    rw [Cluster.localRows,same,deal]
    rfl
  have old := oneTarget _ _ _ _ _ h live fee balance (by simp [rows]) (by simp [rows]) (by decide)
  rw [eq] at old
  exact (by decide : ¬(fee ∈ [job] ∨ balance ∈ [job])) old

def switched : Annex := ⟨[53],none⟩
def accept (p : Annex) := run .commentary x part watch p (signed x part watch p)

theorem substitutionTest :
    run .commentary x part watch switched doc = none ∧
    accept switched = some ⟨some (.act bill),none,[balance],none⟩ ∧
    run .commentary x {part with content := .invoice 42 31 51} watch both doc = none ∧
    run .commentary x part watch mixed doc = none ∧
    run .commentary x whole watch plain doc = none ∧
    run .commentary x part watch both ⟨.yes,[((31,sheet),both),((42,sheet),switched)]⟩ = none ∧
    run .commentary x part watch both ⟨.yes,[((31,sheet),both),((43,sheet),both)]⟩ = none ∧
    run .commentary x part watch both {doc with complete := .unknown} = none := by
  refine ⟨substitution .commentary x part watch switched x part watch both
    (Or.inr (by decide)),?_⟩
  decide




def drafts : File :=
  ⟨.yes,doc.signatures ++ (signed x part watch switched).signatures⟩

theorem rivalDrafts :
    run .commentary x part watch both drafts = some afterPart ∧
    run .commentary x part watch switched drafts =
      some ⟨some (.act bill),none,[balance],none⟩ := by decide

theorem noPartialSuccess :
    accept ⟨[52,54],none⟩ = none ∧ accept ⟨[52,52],none⟩ = none ∧
    accept ⟨[51],none⟩ = none ∧ accept ⟨[52],some (52,50)⟩ = none ∧
    accept ⟨[],some (51,50)⟩ = none ∧ accept ⟨[],some (52,70)⟩ = none ∧
    accept ⟨[],some (52,0)⟩ = none ∧
    run .commentary x whole watch both (signed x whole watch both) = none ∧
    run .commentary x {part with agreed := false} watch both doc = none ∧
    run .commentary x {part with permitted := false} watch both doc = none ∧
    run .quotation x whole watch plain allDoc = none ∧
    run .quotation x part watch both doc = some afterPart := by decide

def testRows (bs : List Bond) :=
  let y := {x with opening := bs}
  run .commentary y part watch both (signed y part watch both)

theorem roster :
    testRows [fee,foreign,job] = none ∧
    testRows [fee,balance,balance,job] = none ∧
    testRows [fee,balance,{job with debtor := 43}] = none ∧
    testRows [fee,balance,{job with source := 7}] = none ∧
    testRows [fee,{balance with creditor := 31,debtor := 42},job] = none ∧
    testRows [fee,balance,job] = some afterPart := by decide

theorem change :
    accept mixed = some ⟨some (.act bill),none,[smaller,job],none⟩ ∧
    holds .commentary x part watch mixed (signed x part watch mixed) (ask smaller) = some true ∧
    holds .commentary x part watch mixed (signed x part watch mixed) (ask balance) = some false ∧
    holds .commentary x part watch both doc (ask smaller) = some false ∧
    accept ⟨[52],some (53,2)⟩ =
      some ⟨some (.act bill),none,[{job with units := 2}],none⟩ := by decide

def missing := {later with entries := [firstBill],full := .unknown}
def silence := {missing with full := .yes, onAct := false}
def bySilence := signed x part silence both
def noneSeen := {missing with full := .yes}
def hidden := {bill with uid := 100, time := ⟨2,0⟩}

theorem incompleteHistory :
    presence part noneSeen = some .no ∧
    run .commentary x part noneSeen both doc = some initial ∧
    presence part missing = some .unknown ∧ run .commentary x part missing both doc = none ∧
    presence part {later with full := .unknown} = some .yes ∧
    run .commentary x part {later with full := .unknown} both doc = none ∧
    presence part {later with full := .conflict} = some .conflict ∧
    run .commentary x part {later with full := .conflict} both doc = none ∧
    run .commentary x part {later with entries := hidden :: later.entries} both doc =
      some ⟨some (.act hidden),none,[job],none⟩ ∧
    run .commentary x part {later with entries := [bill,firstBill]} both doc = none ∧
    run .commentary x part {later with entries := [firstBill,{bill with uid := 102}]} both doc =
      none := by decide

theorem omission :
    run .commentary x part {silence with now := ⟨2,9⟩} both bySilence = some initial ∧
    run .commentary x part silence both bySilence =
      some ⟨some (.omission last),none,[job],none⟩ ∧
    run .commentary x part {silence with full := .unknown} both bySilence = none ∧
    run .commentary x part {silence with entries := [{bill with time := last}]} both bySilence =
      some initial ∧
    run .commentary x part {silence with entries := [{bill with time := ⟨3,1⟩}], now := ⟨3,1⟩}
      both bySilence = some ⟨some (.omission last),none,[job],none⟩ ∧
    run .commentary x part silence both doc = none := by decide

def observe (e : Item Incident) :=
  run .commentary x part {later with entries := [e]} both doc

theorem identity :
    observe {bill with deal := 72} = some initial ∧
    observe {bill with what := .invoice 42 31 51} = some initial ∧
    observe {bill with what := .invoice 42 32 52} = some initial ∧
    observe {bill with what := .invoice 31 42 52} = some initial ∧
    observe {bill with time := ⟨0,9⟩} = some initial ∧
    observe {bill with time := part.effective} =
      some ⟨some (.act {bill with time := part.effective}),none,[job],none⟩ ∧
    observe {bill with time := last} =
      some ⟨some (.act {bill with time := last}),none,[job],none⟩ := by decide

def hundred := {fee with units := 100}
def sole : Layout := ⟨hundred,[hundred,foreign],0⟩
def one := {part with content := firstBill.what}
def once := entire one true true
def pick (a : Term) (p : Annex) := run .commentary sole a watch p (signed sole a watch p)

theorem single :
    pick one both = none ∧
    pick one plain = some ⟨some (.act firstBill),none,[],none⟩ ∧
    pick once plain = some ⟨some (.act firstBill),none,[],none⟩ ∧
    accept plain = some ⟨some (.act bill),none,[balance,job],none⟩ ∧
    accept ⟨[52,53],none⟩ = some afterAll := by decide




namespace Cond67

def ten := {fee with units := 10}
def big := {balance with units := 25}
def outside := {big with deal := 72}
def pair : Document := ⟨ten,big,[big,outside,ten],16⟩
def clause := {part with content := .vote 31 5}
def vote : Item Incident := ⟨102,71,⟨2,3⟩,.vote 31 5⟩
def wrong := {vote with uid := 101,deal := 72,time := ⟨2,1⟩}
def again := {vote with uid := 103,time := ⟨2,6⟩}
def tick : Watch := ⟨[wrong,vote,again],last,vote.time,.yes,true⟩
def changed := {tick with entries := [wrong,{vote with what := .vote 42 5},again]}
def y := Cluster.pairLayout pair
def archive := signed y clause tick plain

theorem changedVoter :
    Relation.run .commentary pair clause tick = some ⟨some (.act vote),none,some big,none⟩ ∧
    Relation.run .commentary pair clause changed = some ⟨none,some ten,some big,none⟩ ∧
    Relation.run .commentary pair clause {changed with now := again.time} =
      some ⟨some (.act again),none,some big,none⟩ ∧
    run .commentary y clause tick plain archive = some ⟨some (.act vote),none,[big],none⟩ ∧
    run .commentary y clause changed plain archive = some ⟨none,some ten,[big],none⟩ ∧
    run .commentary y clause {changed with now := again.time} plain archive =
      some ⟨some (.act again),none,[big],none⟩ := by decide



def bills := {later with entries := [firstBill,bill]}
def evidence := signed y part bills plain

theorem changedReference :
    Relation.run .commentary pair part bills = none ∧
    run .commentary y part bills plain evidence = some ⟨some (.act bill),none,[big],none⟩ ∧
    run .commentary y part
      {bills with entries := [firstBill,{bill with what := .invoice 42 31 51}]}
      plain evidence = some ⟨none,some ten,[big],none⟩ := by decide

end Cond67
end Dogma.Conditions.Relation.TermCluster.Tests
