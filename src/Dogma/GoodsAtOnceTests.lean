import Dogma.GoodsAtOncePapers
import Dogma.RecourseGoodsTests



set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Dogma.Plural.GoodsAtOnce.Tests
open Active External External.Schedule HolderCoincidence
open External.Schedule.Expense (names duty)
open RecourseGoods (Review)
open RecourseGoods.Tests (build receipt grain priceUnit parts sign signed refund)
open Papers (Document)

def exactInput (v : Review) := ofReview v .exactMarks .yes []
def delivery (o : Object) (n : Nat) (peers : List Person) (xs : List Wire)
    (limits : Option Table := none) (scale := 1) : Review :=
  {build (RecourseGoods.Tests.file o n peers) xs limits false true scale with quote := none}

def a := receipt 61 2 10 20 5
def b := receipt 62 2 10 21 7
def direct := [a,b]
def reverseRows := [b,a]
def parcel := delivery grain 12 [11,12] direct parts
def tie := exactInput parcel
def moved := delivery grain 12 [11,12] [a,{b with time := ⟨10,3⟩}] parts
def cash := exactInput (delivery priceUnit 12 [11,12]
  [receipt 61 2 10 20 5 priceUnit,receipt 62 2 10 21 7 priceUnit] parts)
def result12 : Division := ⟨⟨12,12,0,0⟩,grain,10,⟨⟨12,3⟩,[11,12],⟨12,3⟩,⟨24,3⟩⟩⟩

theorem orders (ys) : Within (rows tie.r) ys ↔ ys = direct ∨ ys = reverseRows := by
  have d : Exact.Dated tie.b := (Exact.header_iff _).mp rfl
  rw [← Exact.sequences_iff d.fresh,
    show Exact.sequences (rows tie.r) = [direct,reverseRows] from rfl]
  simp only [List.mem_cons,List.not_mem_nil,or_false]

theorem every (ys) (w : Within (rows tie.r) ys) :
    Paid tie.r ys ∧ book tie.r ys = ⟨12,12,0,0⟩ ∧ Exact.credited tie.r ys 20 61 = 5 ∧
    Exact.credited tie.r ys 21 62 = 7 ∧ unpaid tie.r ys 20 = 0 ∧ unpaid tie.r ys 21 = 0 ∧
    OnOrder tie ys result12 := by
  have d : Exact.Dated tie.b := (Exact.header_iff _).mp rfl
  have p : Paid tie.r ys := (Exact.full_iff d _).mp (by
    rcases (orders _).mp w with rfl|rfl <;> rfl)
  refine ⟨p,?_⟩
  rcases (orders _).mp w with rfl|rfl <;> unfold OnOrder
  all_goals repeat' first | apply And.intro | exact p | rfl

theorem example12 : run tie = some result12 :=
  (allOrders ..).mpr ⟨(Exact.header_iff _).mp rfl,(ordinary_iff _).mp rfl,
    ⟨_,original _⟩,fun ys w => (every ys w).2.2.2.2.2.2⟩

theorem allPeople (p : Person) (q : Ratio) :
    (burden tie p = some q ↔ (p = 10 ∨ p = 11 ∨ p = 12) ∧ q = ⟨12,3⟩) ∧
    (recourse tie p = some q ↔ (p = 11 ∨ p = 12) ∧ q = ⟨12,3⟩) := by
  have h := ((run_iff ..).mp example12).1
  rw [burden_iff,recourse_iff]
  have e : names tie.r = [10,11,12] := rfl
  have t : (duty tie.r).face = 12 := rfl
  have k : tie.r.payer = 10 := rfl
  cases q
  by_cases a : p = 10
  · subst p; simp [h,e,t,k]
  simp [h,e,t,k,a,and_assoc]



theorem fromQuantities (p : Person) (m : p = 11 ∨ p = 12) :
    ∃ z, run tie = some z ∧ z.object = grain ∧ z.ledger = Payout.filled tie.r ∧
      z.burden 10 = some ⟨12,3⟩ ∧ z.recourse p = some ⟨12,3⟩ := by
  have g : ∀ w ∈ rows tie.r, w.what.giver = tie.r.payer := by
    change ∀ w ∈ [a,b], w.what.giver = 10
    simp [a,b,receipt]
  have e : Enough tie.r := by
    intro k r
    change k ∈ [20,21] at r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl <;> exact Nat.le_refl _
  apply (byDeliveries g p grain ⟨12,3⟩).mpr
  refine ⟨(Exact.header_iff _).mp rfl,(ordinary_iff _).mp rfl,e,rfl,?_,?_,rfl,rfl⟩
  · change p ∈ [10,11,12]
    simp [m]
  · rcases m with rfl|rfl <;> decide

theorem originalUnits :
    run (withRows tie reverseRows) = some result12 ∧
    (burden tie 10).bind Ratio.integer = some 4 ∧
    (recourse tie 11).bind Ratio.integer = some 4 ∧
    (recourse tie 12).bind Ratio.integer = some 4 ∧
    result12.parts.together.integer = some 8 ∧
    recourse tie 10 = none ∧ recourse tie 20 = none ∧ recourse tie 99 = none ∧
    outstanding tie 11 = some (grain,⟨12,3⟩) ∧ outstanding tie 12 = some (grain,⟨12,3⟩) := by
  have perm := rerun (i:=tie) (ws:=reverseRows) (.swap a b []) (exchange a b [] rfl)
  refine ⟨perm.symm.trans example12,?_⟩
  repeat' first | apply And.intro | rfl

theorem oldInputs :
    Exact.read tie.b = some ⟨⟨12,12,0,0⟩,none⟩ ∧ Trace.ordered (rows tie.r) = false ∧
    Payout.ledger tie.r = none ∧ RecourseGoods.portion parcel 11 = none ∧
    RecourseGoods.Burden.share parcel 12 = none ∧ Exact.Shares.allocation tie.b = none ∧
    duty tie.r = duty moved.r ∧ run (exactInput moved) = some result12 ∧
    RecourseGoods.Burden.share moved 11 = some ⟨12,3⟩ ∧
    (∀ p, recourse (exactInput moved) p = RecourseGoods.portion moved p) ∧
    run cash = none ∧ Exact.Shares.allocation cash.b = some result12.parts ∧
    Exact.Shares.recourse cash.b 12 = some ⟨12,3⟩ := by
  have md : Exact.Dated (exactInput moved).b := (Exact.header_iff _).mp rfl
  have s : Trace.Admissible (rows moved.r) := (Trace.ordered_iff _).mp rfl
  refine ⟨rfl,rfl,rfl,rfl,rfl,(priorExact example12).2.1,rfl,rfl,rfl,
      prior (v:=moved) (t:=.exactMarks) (k:=.yes) (es:=[]) md s,?_⟩
  repeat' first | apply And.intro | rfl

def triple (n : Nat) (xs := direct) := exactInput (delivery grain n [11,12] xs)
def halves := exactInput (delivery grain 12 [11,12]
    [receipt 61 2 10 20 10,receipt 62 2 10 21 14] parts 2)
def pair := exactInput (delivery grain 12 [11] direct parts)
def wrongRight := exactInput (delivery grain 12 [11,12] direct (some [(20,6),(21,6)]))

theorem limits :
    book halves.r (rows halves.r) = ⟨24,24,0,0⟩ ∧
    (recourse halves 11).bind Ratio.integer = some 4 ∧
    (recourse pair 11).bind Ratio.integer = some 6 ∧ recourse pair 12 = none ∧
    (burden pair 10).bind Ratio.integer = some 6 ∧
    book (triple 13).r direct = ⟨12,12,0,1⟩ ∧ run (triple 13) = none ∧
    book wrongRight.r direct = ⟨12,11,0,1⟩ ∧ unpaid wrongRight.r direct 20 = 1 ∧
    unpaid wrongRight.r direct 21 = 0 ∧ run wrongRight = none ∧
    run (triple 12) = some result12 ∧
    run (withRows tie [a,receipt 62 2 10 21 6]) = none ∧
    run (withRows tie [a,receipt 62 2 10 21 8]) =
      some {result12 with ledger := ⟨13,12,0,0⟩} := by
  repeat' first | apply And.intro | rfl

def askAs (i : Input) (p : Person) : Input :=
  {i with b := {i.b with r := {i.r with payer := p}}}
def b11 := receipt 62 2 11 21 7
def splitPayers := withRows tie [a,b11]
def all11 := withRows tie [receipt 61 2 11 20 5,b11]

theorem participants :
    Exact.header splitPayers.b = true ∧ book splitPayers.r [a,b11] = ⟨5,5,7,0⟩ ∧
    book splitPayers.r [b11,a] = ⟨5,5,7,0⟩ ∧
    run splitPayers = none ∧ run (askAs splitPayers 11) = none ∧
    run (askAs tie 11) = none ∧ run all11 = none ∧
    run (askAs all11 11) =
      some {result12 with payer:=11,parts:={result12.parts with people:=[10,12]}} ∧
    recourse (askAs all11 11) 10 = some ⟨12,3⟩ ∧ recourse (askAs all11 11) 11 = none ∧
    run (withRows tie [a,receipt 62 2 99 21 7]) = none ∧
    run (withRows tie [a,receipt 62 2 10 22 7]) = none ∧
    run (exactInput (delivery grain 12 [11,11] direct parts)) = none := by
  repeat' first | apply And.intro | rfl

def blank := triple 12 []
def six := receipt 70 2 10 20 6
def first : Document := ⟨501,six,.yes⟩
def second : Document := ⟨502,{six with uid := 71},.yes⟩
def again : Document := ⟨502,six,.yes⟩
def da : Document := ⟨601,a,.yes⟩
def db : Document := ⟨602,b,.yes⟩
def conflict5 : Document := ⟨603,{b with uid := 61},.yes⟩

theorem documents :
    Papers.receive blank [first,again] = some (triple 12 [six]) ∧
    book (triple 12 [six]).r [six] = ⟨6,6,0,6⟩ ∧
    Papers.submit blank [first,again] = none ∧
    Papers.submit blank [first,second] = some result12 ∧
    Papers.submit blank [da,db] = some result12 ∧
    Papers.submit tie [da,db,{da with number := 700}] = some result12 ∧
    Papers.receive tie [da] = none ∧ Papers.receive blank [da,conflict5] = none ∧
    Papers.receive blank [da,{db with number := 601}] = none ∧
    Papers.receive blank [first,{second with identified:=.unknown}] = none ∧
    run (triple 12 [six,six]) = none ∧ run (triple 12 [a,{b with uid:=61}]) = none := by
  repeat' first | apply And.intro | rfl



theorem copies :
    first.number ≠ again.number ∧ first.transfer = again.transfer ∧
    first.transfer.what = second.transfer.what ∧ first.transfer.time = second.transfer.time ∧
    first.transfer.uid ≠ second.transfer.uid ∧
    Papers.submit blank [first,again] = Papers.submit blank [first] ∧
    Papers.submit blank [first,second] ≠ Papers.submit blank [first,again] := by
  refine ⟨by decide,rfl,rfl,rfl,by decide,?_,?_⟩
  · exact (Papers.noDouble (i:=blank) (ds:=[first]) (d:=first) (x:=again)
      ((Papers.verified_iff _).mp rfl) (.head _) rfl).2
  rw [documents.2.2.1,documents.2.2.2.1]
  simp




def contest := triple 5 [a,b11]
theorem counterexample :
    Exact.Dated contest.b ∧ Within (rows contest.r) [b11,a] ∧
    Paid contest.r [a,b11] ∧ ¬ Paid contest.r [b11,a] ∧
    book contest.r [a,b11] = ⟨5,5,0,0⟩ ∧ book contest.r [b11,a] = ⟨5,0,5,0⟩ ∧
    book (askAs contest 11).r [b11,a] = ⟨7,5,0,0⟩ ∧
    run contest = none ∧ run (askAs contest 11) = none ∧
    run (withRows contest [b11,a]) = none := by
  have d : Exact.Dated contest.b := (Exact.header_iff _).mp rfl
  have w : Within (rows contest.r) [b11,a] := exchange a b11 [] rfl
  have bad : ¬ Paid contest.r [b11,a] := fun h =>
    (by decide : (0:Nat) ≠ 5) ((Exact.full_iff d _).mpr h)
  refine ⟨d,w,(Exact.full_iff d _).mp rfl,bad,rfl,rfl,rfl,wrongOrder w bad,rfl,?_⟩
  exact (rerun (i:=contest) (ws:=[b11,a]) (.swap a b11 []) w).symm.trans (wrongOrder w bad)

def excess := triple 11
def extra11 := receipt 63 4 11 20 3

theorem excessBoundary :
    Exact.header excess.b = true ∧ Exact.read excess.b = none ∧
    Exact.credited excess.r direct 20 61 = 5 ∧ Exact.credited excess.r direct 20 62 = 6 ∧
    Exact.credited excess.r reverseRows 20 61 = 4 ∧ Exact.credited excess.r reverseRows 20 62 = 7 ∧
    recourse excess 11 = some ⟨11,3⟩ ∧ recourse (triple 11 reverseRows) 12 = some ⟨11,3⟩ ∧
    (recourse excess 11).bind Ratio.integer = none ∧
    book (triple 12 [a,b,extra11]).r [a,b,extra11] = ⟨12,12,0,0⟩ ∧
    run (triple 12 [a,b,extra11]) = some result12 ∧
    book (triple 14 [a,b,extra11]).r [a,b,extra11] = ⟨12,12,2,0⟩ ∧
    run (triple 14 [a,b,extra11]) = none := by
  repeat' first | apply And.intro | rfl

def pact : ShareBack.Contract.Deed :=
  ⟨duty tie.r,10,⟨10,6⟩,.personal [(11,.give 90),(12,.work 43)]⟩
def byText (d := pact) := exactInput (signed (sign d) parcel)
def revised := {pact with terms:=.personal [(11,.give 90),(12,.give 91)]}

theorem agreements :
    RecourseGoods.terms (byText pact).review = .special pact ∧
    Expense.Applies (RecourseGoods.now (byText pact).review) pact ∧
    run (byText pact) = none ∧
    run {byText pact with cut := ⟨10,5⟩} = some result12 ∧
    run {byText pact with cut := ⟨10,6⟩} = none ∧
    run (byText {pact with payer:=11}) = some result12 ∧
    run (exactInput (signed (sign pact [10,11]) parcel)) = some result12 ∧
    RecourseGoods.terms (signed (sign pact ++ sign revised) parcel) = .conflict ∧
    run (exactInput (signed (sign pact ++ sign revised) parcel)) = none := by
  have v : Expense.Applies (RecourseGoods.now (byText pact).review) pact :=
    (Expense.applicable ..).mp rfl
  refine ⟨rfl,v,special v,?_⟩
  repeat' first | apply And.intro | rfl

def reimbursed (xs : List Passive.Step) := exactInput {parcel with r:={parcel.r with internal:=xs}}
def one := refund 80 5 11 1
def three := refund 81 6 11 3
def paidBack := reimbursed [one,three]

theorem balances :
    outstanding (reimbursed [one]) 11 = some (grain,⟨9,3⟩) ∧
    outstanding {paidBack with cut:=⟨10,5⟩} 11 = some (grain,⟨9,3⟩) ∧
    inKindAccount paidBack 11 = some ⟨grain,⟨12,3⟩,⟨12,0,0⟩⟩ ∧
    outstanding paidBack 11 = none ∧ outstanding paidBack 12 = some (grain,⟨12,3⟩) ∧
    recourse paidBack 11 = some ⟨12,3⟩ ∧
    inKindAccount (reimbursed [refund 80 5 11 5]) 11 = some ⟨grain,⟨12,3⟩,⟨12,0,3⟩⟩ ∧
    inKindAccount (reimbursed [refund 80 5 11 40 priceUnit]) 12 = none ∧
    inKindAccount (reimbursed [refund 80 5 11 1 grain 12]) 11 = none ∧
    run (reimbursed [refund 80 4 11 1]) = none ∧ run (reimbursed [one,one]) = none ∧
    run (reimbursed [refund 61 5 11 1]) = none := by
  repeat' first | apply And.intro | rfl

def extraLate := receipt 63 7 10 20 2
def variant (o : Object) := withRows tie [a,receipt 62 2 10 21 7 o]

theorem refusal :
    run {tie with b:={tie.b with timing:=.unresolved}} = none ∧
    run {tie with b:={tie.b with dependenciesKnown:=.unknown}} = none ∧
    run {tie with b:={tie.b with edges:=[(61,62)]}} = none ∧
    run {tie with fungible:=.unknown} = none ∧
    run (variant (.thing 82)) = none ∧ run (variant (.work 81)) = none ∧
    run (variant priceUnit) = none ∧
    run (exactInput (delivery (.work 81) 12 [11,12]
      [receipt 61 2 10 20 5 (.work 81),receipt 62 2 10 21 7 (.work 81)] parts)) = none ∧
    run (exactInput (build (duty tie.r) direct parts true)) = none ∧
    run (exactInput (build (duty tie.r) direct parts false false)) = none ∧
    run (exactInput {parcel with r:={parcel.r with expense:=.unknown}}) = none ∧
    run (exactInput {parcel with r:={parcel.r with expense:=.no}}) = none ∧
    run (exactInput {parcel with r:={parcel.r with full:=.unknown}}) = none ∧
    run (exactInput {parcel with r:={parcel.r with x:={parcel.r.x with complete:=.unknown}}}) = none ∧
    run {tie with cut:=⟨10,3⟩} = none ∧ run (withRows tie [a,b,extraLate]) = none ∧
    run (withRows tie [a,{b with deal:=18}]) = none ∧
    run (withRows tie [a,receipt 62 5 10 21 7]) = none ∧
    run (withRows tie []) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.GoodsAtOnce.Tests
