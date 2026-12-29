import Dogma.TierPriceClaims

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000
namespace Dogma.Exchange.Batch.TierPrice.Tests



def lot : Bond := ⟨501,84,17,.agreement,41,72,.doAct,.thing 23,3⟩
def cash : Bond := ⟨502,84,17,.agreement,72,41,.doAct,.money 2,6⟩
def base : Package.Contract :=
  { supply := ⟨lot,true,false,false,[⟨.terms,501,none,none⟩]⟩
    cash := cash, divisiblePrice := true, conversion := .unknown
    sequence := .calendar, due := ⟨4,9⟩ }
def a : Table := ⟨base,[1,2,3]⟩
def advance : Table := ⟨{base with sequence:=.advance},a.prices⟩
def waitAll : Table := ⟨{base with sequence:=.afterAll},a.prices⟩
def g := sent lot 1 151 ⟨3,1⟩
def h := sent lot 1 152 ⟨5,3⟩
def i := sent lot 1 153 ⟨6,1⟩
def xs : Entries := [g,h,i]
def one : Moment := ⟨5,1⟩
def two : Moment := ⟨5,4⟩
def ask (c : Table) (ys : Entries) (u : Moment) (n : Nat) (e : EvidenceAtTrial := {}) :=
  court c ys u e (priceClaim c.order n)
def request (c : Table) (ys : Entries) (u : Moment) (n : Nat) (e : EvidenceAtTrial := {}) :=
  court c ys u e (goodsClaim c.order n)

theorem first : Facts a xs one ⟨1,0⟩ := (read_iff ..).mp rfl
theorem second : Facts a xs two ⟨2,0⟩ := (read_iff ..).mp rfl



theorem graduated :
    evaluate a xs one .author {} (priceClaim a.order 1) =
      some ⟨⟨⟨⟨1,0⟩,1,5,⟨0,1,0⟩,0,some {cash with units:=1},none⟩,
        ⟨cash,6,5,.short⟩,.fixed 5,.fixed 5⟩,⟨0,0⟩,.pass⟩ ∧
    evaluate a xs two .author {} (priceClaim a.order 3) =
      some ⟨⟨⟨⟨2,0⟩,3,3,⟨0,3,0⟩,0,some {cash with units:=3},none⟩,
        ⟨cash,6,3,.short⟩,.fixed 3,.fixed 3⟩,⟨0,0⟩,.pass⟩ ∧
    ask a xs one 2 = some .insufficient ∧ ask a xs two 4 = some .insufficient ∧
    ask a xs base.due 1 = some .early ∧
    ask a xs i.time 6 = some .pass ∧ ask a xs i.time 7 = some .amount ∧
    read a xs ⟨3,0⟩ = some ⟨0,0⟩ ∧ read a xs g.time = some ⟨1,0⟩ ∧
    read a xs ⟨5,2⟩ = some ⟨1,0⟩ ∧ read a xs h.time = some ⟨2,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem allAmounts (n : Nat) (r : Remedy) :
    (choice a xs one .author r n = some .allowed ↔ 0<n ∧ n≤5) ∧
    (choice a xs two .author r n = some .allowed ↔ 0<n ∧ n≤3) ∧
    (ask a xs one n = some .pass ↔ 0<n ∧ n≤1) ∧
    (ask a xs two n = some .pass ↔ 0<n ∧ n≤3) := by
  unfold ask
  rw [money_iff first (by decide) rfl,money_iff second (by decide) rfl,
    seller first,seller second]
  change ((true=true ∧ 1<3 ∧ 0<n ∧ 0+n≤6 ∧ n≤5) ↔ _) ∧
    ((true=true ∧ 2<3 ∧ 0<n ∧ 0+n≤6 ∧ n≤3) ↔ _) ∧
    ((0<n ∧ true=true ∧ 0+n≤1) ↔ _) ∧ ((0<n ∧ true=true ∧ 0+n≤3) ↔ _)
  simp only [true_and,and_true,eq_self_iff_true]
  omega

def special (m : Nat) (s : Option Nat := none) : Table :=
  ⟨{base with rules:={suspend:={mandatory:=some m, agreed:=s}}},a.prices⟩
def flat : Table := {a with prices := [2,2,2]}
def flatCap : Table := {(special 3) with prices := [2,2,2]}



theorem quotedLimits :
    choice a xs one .author .suspend 6 = some .excluded ∧
    choice a xs one .narrow .suspend 6 = some .unresolved ∧
    choice a xs one .narrow .suspend 7 = some .excluded ∧
    choice a xs one .plusFull .suspend 6 = some .allowed ∧
    choice a xs one .plusFull .abandon 6 = some .excluded ∧
    choice a xs one .narrow .abandon 5 = some .allowed ∧
    choice a xs one .narrow .suspend 0 = some .excluded ∧
    choice (special 0) xs one .narrow .suspend 1 = some .excluded ∧
    choice (special 3) xs one .narrow .suspend 3 = some .unresolved ∧
    choice (special 3) xs one .narrow .suspend 4 = some .excluded ∧
    choice (special 3) xs one .author .suspend 4 = some .excluded ∧
    choice (special 3) xs one .plusFull .suspend 4 = some .excluded ∧
    choice (special 3) xs one .author .abandon 5 = some .allowed ∧
    choice (special 3 (some 5)) xs one .narrow .suspend 3 = some .allowed ∧
    choice (special 3 (some 5)) xs one .narrow .suspend 4 = some .excluded ∧
    choice (special 6 (some 2)) xs one .author .suspend 3 = some .excluded ∧
    choice (special 6 (some 6)) xs one .author .suspend 6 = some .allowed ∧
    choice flatCap xs one .narrow .suspend 4 = some .excluded ∧
    Package.choice flatCap.book xs one .narrow .suspend ⟨4,1⟩ = none := by
  repeat' first | apply And.intro | rfl

theorem waitAndExercise (r : Remedy) :
    choice a xs base.due .author r 1 = some .excluded ∧
    choice a xs ⟨4,10⟩ .author r 5 = some .allowed ∧
    choice a xs one .author r 6 = some .excluded ∧
    choice a xs two .author r 3 = some .allowed ∧
    choice a xs two .author r 4 = some .excluded ∧
    choice a xs i.time .author r 1 = some .excluded ∧
    (inspect waitAll xs one .author).map (fun y => y.bound r) = some (.deferred 6) ∧
    (inspect waitAll xs one .author).map (fun y => y.statement.moneyDue) =
      some (some {cash with units:=1}) ∧
    ask waitAll xs two 1 = some .early ∧ ask waitAll xs i.time 6 = some .pass ∧
    exercise .suspend 6 5 = ⟨1,5,0⟩ ∧ exercise .abandon 6 5 = ⟨1,0,5⟩ := by
  cases r <;> repeat' first | apply And.intro | rfl

def pay (n : Nat) := sent cash n 162 ⟨5,2⟩
def mixed (n : Nat) := [g,pay n,h,i]

theorem payment (r : Remedy) :
    ask a (mixed 2) one 1 = some .pass ∧
    ask a (mixed 2) (pay 2).time 1 = some .insufficient ∧
    ask a (mixed 2) two 1 = some .pass ∧ ask a (mixed 2) two 2 = some .insufficient ∧
    ask a (mixed 3) two 1 = some .insufficient ∧
    ask a (mixed 6) two 1 = some .amount ∧
    choice a (mixed 4) two .author r 2 = some .allowed ∧
    choice a (mixed 4) two .author r 3 = some .excluded ∧
    choice a (mixed 6) two .narrow r 1 = some .excluded ∧
    request a (mixed 2) (pay 2).time 1 = some .insufficient ∧
    request a (mixed 3) (pay 3).time 1 = some .pass ∧
    request a (mixed 3) (pay 3).time 2 = some .insufficient ∧
    request a (mixed 3) two 1 = some .insufficient := by
  cases r <;> repeat' first | apply And.intro | rfl



def wholeAdvance : Table := ⟨{advance.base with awaitWhole:=true},a.prices⟩
theorem reverseMeasure (r : Remedy) :
    evaluate advance [pay 2] two .author {} (goodsClaim advance.order 1) =
      some ⟨⟨⟨⟨0,2⟩,0,6,⟨0,0,2⟩,1,none,some {lot with units:=1}⟩,
        ⟨lot,3,1,.short⟩,.fixed 1,.fixed 1⟩,⟨0,0⟩,.pass⟩ ∧
    request advance [pay 2] two 2 = some .insufficient ∧
    request advance [pay 3] two 2 = some .pass ∧
    choice advance [pay 2] two .author r 1 = some .allowed ∧
    choice advance [pay 2] two .author r 2 = some .excluded ∧
    choice advance [pay 1] two .author r 2 = some .allowed ∧
    choice advance (mixed 1) two .author r 2 = some .excluded ∧
    choice advance [pay 6] two .author r 1 = some .excluded ∧
    (inspect wholeAdvance [pay 2] two .author).map (fun y => y.bound r) = some (.deferred 3) ∧
    request wholeAdvance [pay 2] two 1 = some .early := by
  cases r <;> repeat' first | apply And.intro | rfl

def shifted : Table := {a with prices:=[3,2,1]}
theorem attackAverage :
    read shifted xs one = read a xs one ∧ read shifted xs two = read a xs two ∧
    ask shifted xs one 3 = some .pass ∧ ask a xs one 3 = some .insufficient ∧
    ask shifted xs two 5 = some .pass ∧ ask a xs two 5 = some .insufficient ∧
    ask flat xs one 2 = some .pass ∧ ask a xs one 2 = some .insufficient ∧
    ask flat xs two 4 = some .pass ∧ ask a xs two 4 = some .insufficient ∧
    choice flat xs one .author .abandon 5 = some .excluded ∧
    choice a xs one .author .abandon 5 = some .allowed ∧
    (Package.sums a.book ⟨1,0⟩).acceptedPrice.exact 1 = some 2 ∧
    (Package.sums a.book ⟨2,0⟩).acceptedPrice.exact 1 = some 4 := by
  repeat' first | apply And.intro | rfl

theorem flatWitness (n : Nat) :
    Facts flat xs two ⟨2,0⟩ ∧ Flat flat 2 ∧
    (ask flat xs two n = some .pass ↔
     Package.court .accepted flat.book {} xs two {} (priceClaim flat.order n) = some .pass) := by
  have j : Facts flat xs two ⟨2,0⟩ := (read_iff ..).mp rfl
  have f : Flat flat 2 := by simp [Flat,flat]
  exact ⟨j,f,(flatCourt j f n).1⟩


def offeredGoods := sent lot 3 171 one
def offeredCash := sent cash 6 172 one
def receipt : Moment := ⟨7,1⟩
def later : Moment := ⟨8,1⟩
def gotGoods := {offeredGoods with time:=receipt}
def gotCash := {offeredCash with time:=receipt}
def showOnly (x : Item Delivery) : EvidenceAtTrial := {pending:=some x}
def handed (x : Item Delivery) : EvidenceAtTrial :=
  {pending:=some x,physicallyTransferred:=true}

theorem initiative :
    lead advance [gotGoods] .seller true offeredGoods = some .reversed ∧
    lead a [gotGoods] .seller true offeredGoods = some .regular ∧
    lead a [gotCash] .buyer true offeredCash = some .reversed ∧
    lead advance [gotCash] .buyer true offeredCash = some .regular ∧
    lead advance [gotGoods] .seller false offeredGoods = none ∧
    lead a [gotCash] .buyer false offeredCash = none ∧
    lead a [] .seller true offeredCash = none ∧
    lead advance [] .buyer true offeredGoods = none ∧
    lead a [g] .buyer true offeredCash = none ∧
    lead advance [] .seller true (sent lot 4 171 one) = none ∧
    lead advance [] .seller true {offeredGoods with what:={offeredGoods.what with recipient:=41}} = none := by
  repeat' first | apply And.intro | rfl

theorem reversedClaims (n : Nat) :
    (ask advance [gotGoods] later n = some .pass ↔ 0<n ∧ n≤6) ∧
    (request a [gotCash] later n = some .pass ↔ 0<n ∧ n≤3) := by
  have left := reversal advance .seller offeredGoods receipt later [] ⟨3,0⟩ n
    rfl rfl rfl rfl ((read_iff ..).mp rfl)
  have right := reversal a .buyer offeredCash receipt later [] ⟨0,6⟩ n
    rfl rfl rfl rfl ((read_iff ..).mp rfl)
  have l : ask advance [gotGoods] later n = some .pass ↔
      0<n ∧ true=true ∧ 0+n≤6 := left.2.2.2
  have r : request a [gotCash] later n = some .pass ↔
      0<n ∧ true=true ∧ 0+n≤3 := right.2.2.2
  simp [l,r]

theorem showingAndReceipt :
    (evaluate advance [gotGoods] one .author (showOnly offeredGoods) (priceClaim advance.order 6)).map
      (fun y => (y.evidence,y.calculation.statement.moneyDue,y.status)) =
        some (⟨3,0⟩,none,.insufficient) ∧
    (evaluate advance [gotGoods] one .author (handed offeredGoods) (priceClaim advance.order 6)).map
      (fun y => (y.evidence,y.calculation.statement.moneyDue,y.status)) =
        some (⟨3,3⟩,none,.insufficient) ∧
    (evaluate advance [gotGoods] receipt .author {} (priceClaim advance.order 6)).map
      (fun y => (y.evidence,y.calculation.statement.moneyDue,y.status)) =
        some (⟨0,0⟩,some cash,.pass) ∧
    read advance [gotGoods] base.due = some ⟨0,0⟩ ∧
    read advance [gotGoods] receipt = some ⟨3,0⟩ ∧
    request a [gotCash] one 3 (showOnly offeredCash) = some .insufficient ∧
    request a [gotCash] one 3 (handed offeredCash) = some .insufficient ∧
    request a [gotCash] receipt 3 = some .pass ∧
    ask advance [gotGoods] receipt 6 (handed offeredGoods) = none ∧
    court a [gotCash] later {} {(goodsClaim a.order 1) with fromPerson:=41} = some .wrongParty ∧
    court advance [gotGoods] later {} {(priceClaim advance.order 6) with key:=501} = some .wrongParty ∧
    ask advance [gotGoods] later 0 = some .amount := by
  repeat' first | apply And.intro | rfl



def paid := sent cash 6 173 later
def partly := sent cash 2 174 later
def supplied := sent lot 1 175 later

theorem openOutcome :
    ask advance [gotGoods] receipt 6 = some .pass ∧
    ask advance [gotGoods,paid] receipt 6 = some .pass ∧
    inspect advance [gotGoods] receipt .author =
      inspect advance [gotGoods,paid] receipt .author ∧
    read advance [gotGoods] later = some ⟨3,0⟩ ∧
    read advance [gotGoods,paid] later = some ⟨3,6⟩ ∧
    ask advance [gotGoods] later 6 = some .pass ∧
    ask advance [gotGoods,paid] later 1 = some .amount ∧
    ask advance [gotGoods,partly] later 4 = some .pass ∧
    ask advance [gotGoods,partly] later 5 = some .amount ∧
    request a [gotCash,supplied] receipt 3 = some .pass ∧
    request a [gotCash,supplied] later 2 = some .pass ∧
    request a [gotCash,supplied] later 3 = some .amount := by
  repeat' first | apply And.intro | rfl

def single : Table :=
  ⟨{base with supply:={base.supply with provisions:=[]},voluntaryPieces:=[151]},a.prices⟩
def bad := {h with what:={h.what with recipient:=41}}

theorem rejection :
    inspect {a with prices:=[]} xs one .author = none ∧
    inspect {a with prices:=[3,3]} xs one .author = none ∧
    inspect {a with prices:=[1,2,4]} xs one .author = none ∧
    inspect {a with prices:=[1,0,5]} xs one .author = none ∧
    inspect ⟨{base with conversion:=.uniform},a.prices⟩ xs one .author = none ∧
    read ⟨{base with divisiblePrice:=false},a.prices⟩ xs one = none ∧
    read ⟨{base with supply:={base.supply with separable:=false}},a.prices⟩ xs one = none ∧
    read ⟨{base with cash:={cash with creditor:=42}},a.prices⟩ xs one = none ∧
    read ⟨{base with cash:={cash with object:=.thing 2}},a.prices⟩ xs one = none ∧
    read ⟨{base with daily:=[(3,0)]},a.prices⟩ xs one = none ∧
    read a [g,bad] one = some ⟨1,0⟩ ∧ read a [g,bad] two = none ∧
    read a [h,g] two = none ∧ read a [g,{h with uid:=151}] two = none ∧
    read a [g,{h with deal:=85}] two = none ∧ read a [pay 7] two = none ∧
    read a [g,sent lot 3 156 two] two = none ∧
    read single [g,h] two = none ∧
    read single [g,sent lot 2 156 two] two = some ⟨3,0⟩ := by
  repeat' first | apply And.intro | rfl



theorem oneRecord (r : Remedy) :
    ∃ y, evaluate a xs one .author {} (priceClaim a.order 1) = some y ∧
      y.status = .pass ∧ (y.calculation.bound r).test 5 = .allowed ∧
      y.calculation.statement.moneyDue = some {cash with units:=1} := by
  refine ⟨_,graduated.1,rfl,?_,rfl⟩
  cases r <;> rfl



theorem notIdentified :
    ∃ b, a.base = b.base ∧ Facts a xs one ⟨1,0⟩ ∧ Facts b xs one ⟨1,0⟩ ∧
      (account a ⟨1,0⟩).moneyDue ≠ (account b ⟨1,0⟩).moneyDue ∧
      choice a xs one .author .suspend 5 ≠ choice b xs one .author .suspend 5 := by
  exact ⟨shifted,rfl,first,(read_iff ..).mp rfl,by decide,by decide⟩

end Dogma.Exchange.Batch.TierPrice.Tests
