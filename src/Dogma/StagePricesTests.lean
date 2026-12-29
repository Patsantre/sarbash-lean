import Dogma.StagePricesCourt

set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1600000

namespace Dogma.Exchange.Batch.StagePrices.Tests
open TierPrice (Table)



def atPos (i : Nat) : Moment := ⟨4,i⟩
def work (n : Nat) : Bond := ⟨71,17,91,.agreement,11,22,.doAct,.work 8,n⟩
def cash (n : Nat) : Bond := ⟨72,17,91,.agreement,22,11,.doAct,.money 9,n⟩
def terms (k : Key) : List Instalments.Piece := [⟨.terms,k,none,none⟩]
def contract (lot : Bond) (price : Nat) (s : Sequence) (div : Bool) : Package.Contract :=
  {supply:=⟨lot,div,false,false,terms 71⟩,cash:=cash price,divisiblePrice:=true,
   sequence:=s,due:=atPos 0,conversion:=.unknown}
def table (s : Sequence) : Table := ⟨contract (work 3) 5 s true,[2,1,2]⟩
def a := table .calendar
def pre := table .advance
def tape : Entries :=
  [sent (work 3) 1 101 (atPos 1),sent (work 3) 1 102 (atPos 2)]
def first : Sheet := ⟨⟨1,0⟩,[2],[1,2]⟩
def second : Sheet := ⟨⟨2,0⟩,[2,1],[2]⟩

theorem critic (ps : List Nat) (xs : Entries) (t : Moment) :
    TierPrice.read {a with prices:=ps} xs t = none ∧
    Package.read a.book tape (atPos 1) = some ⟨1,0⟩ ∧
    Package.read a.book tape (atPos 2) = some ⟨2,0⟩ ∧
    read a (.ordered tape) (atPos 1) = some first ∧
    read a (.ordered tape) (atPos 2) = some second := by
  repeat' first | apply And.intro | rfl

def part (ids : List Nat) : Piece := ⟨(sent (work 3) ids.length 0 (atPos 0)).what,ids⟩
def pay (n : Nat) : Piece := ⟨(sent (cash 5) n 0 (atPos 0)).what,[]⟩
def takeAt (i : Nat) (p : Piece) : Item Act := ⟨100+i,17,atPos i,.accepted p⟩
def giveAt (i : Nat) (p : Piece) : Item Piece := ⟨100+i,17,atPos i,p⟩
def undo (i j : Nat) : Item Act := ⟨100+i,17,atPos i,.returned (100+j)⟩
def journal (xs : Tape) := History.named (terms 72) xs



def stream : Tape :=
  [takeAt 1 (part [1]),takeAt 2 (part [2]),takeAt 3 (pay 1),
   takeAt 4 (pay 3),takeAt 5 (pay 1),takeAt 6 (part [3])]
def book := journal stream
def inspect (c : Table) (b : History) (i : Nat) (actor : Side) (s : Side) (n : Nat) :=
  (evaluate c b (atPos i) actor .author (TierPrice.demand c s n)).map fun w =>
    (w.statement.acceptedPrice,w.statement.received.paid,w.statement.moneyDue,
      w.moneyRoom,w.suspend,w.abandon,w.status)
def ask (c : Table) (b : History) (i : Nat) (s : Side) (n : Nat) :=
  court c b (atPos i) (TierPrice.demand c s n)

theorem sameHistory :
    read a book (atPos 1) = read a (.ordered tape) (atPos 1) ∧
    read a book (atPos 2) = read a (.ordered tape) (atPos 2) ∧
    inspect a book 1 .buyer .seller 2 =
      some (2,0,some (cash 2),3,some (.fixed 3),some (.fixed 3),some .pass) ∧
    inspect a book 2 .buyer .seller 3 =
      some (3,0,some (cash 3),2,some (.fixed 2),some (.fixed 2),some .pass) ∧
    inspect a book 3 .buyer .seller 2 =
      some (3,1,some (cash 2),2,some (.fixed 2),some (.fixed 2),some .pass) ∧
    inspect a book 4 .buyer .buyer 1 =
      some (3,4,none,1,some (.fixed 1),some (.fixed 1),some .insufficient) ∧
    inspect a book 5 .buyer .buyer 1 =
      some (3,5,none,0,some (.fixed 0),some (.fixed 0),some .pass) ∧
    inspect a book 6 .buyer .buyer 1 =
      some (5,5,none,0,some (.fixed 0),some (.fixed 0),some .amount) := by
  repeat' first | apply And.intro | rfl

theorem twoCuts (r : Remedy) (n : Nat) :
    (choose a book (atPos 1) .buyer .author r n = some .allowed ↔ 0 < n ∧ n ≤ 3) ∧
    (choose a book (atPos 2) .buyer .author r n = some .allowed ↔ 0 < n ∧ n ≤ 2) ∧
    (Maximum a book (atPos 1) r n ↔ n = 3) ∧
    (Maximum a book (atPos 2) r n ↔ n = 2) ∧
    (ask a book 1 .seller n = some .pass ↔ 0 < n ∧ n ≤ 2) ∧
    (ask a book 2 .seller n = some .pass ↔ 0 < n ∧ n ≤ 3) := by
  have f : Facts a book (atPos 1) first := (read_iff ..).mp rfl
  have g : Facts a book (atPos 2) second := (read_iff ..).mp rfl
  have h : Occasion a first (atPos 1) := by
    exact ⟨rfl,rfl,rfl,by decide,by decide⟩
  have j : Occasion a second (atPos 2) := by
    exact ⟨rfl,rfl,rfl,by decide,by decide⟩
  simp only [ask,TierPrice.demand]
  rw [moneyTest f rfl,moneyTest g rfl,exactPrice f rfl h (by decide),
    exactPrice g rfl j (by decide),seller f,seller g]
  simp only [h,j,true_and,show room a first = 3 from rfl,show room a second = 2 from rfl,
    show TierPrice.total first.kept = 2 from rfl,show TierPrice.total second.kept = 3 from rfl,
    show divisible a.order = true from rfl,show mature a.order first.z (atPos 1) = true from rfl,
    show mature a.order second.z (atPos 2) = true from rfl,show a.face = 5 from rfl,
    show first.z.paid = 0 from rfl,show second.z.paid = 0 from rfl,true_or]
  omega

theorem directions :
    choose a book (atPos 1) .buyer .author .suspend 3 = some .allowed ∧
    choose a book (atPos 1) .buyer .author .abandon 4 = some .excluded ∧
    choose a book (atPos 1) .seller .author .suspend 1 = none ∧
    choose a book (atPos 1) .buyer .narrow .suspend 5 = some .unresolved ∧
    choose a book (atPos 1) .buyer .narrow .suspend 6 = some .excluded ∧
    choose a book (atPos 1) .buyer .narrow .abandon 4 = some .excluded ∧
    choose a book (atPos 1) .buyer .plusFull .suspend 5 = some .allowed ∧
    choose a book (atPos 2) .buyer .author .suspend 0 = some .excluded ∧
    choose a book (atPos 2) .buyer .author .abandon 2 = some .allowed ∧
    choose a book (atPos 2) .buyer .author .suspend 3 = some .excluded ∧
    ask a book 3 .seller 3 = some .insufficient ∧
    ask a book 3 .buyer 1 = some .insufficient ∧
    ask a book 4 .seller 1 = some .insufficient ∧
    ask a book 5 .buyer 2 = some .amount := by
  repeat' first | apply And.intro | rfl



def gaps := journal
  [takeAt 1 (part [1]),takeAt 2 (part [3]),undo 3 1,takeAt 4 (part [2]),
   undo 5 2,takeAt 6 (pay 3),undo 7 6,takeAt 8 (part [1])]

theorem omitted :
    read a gaps (atPos 2) = some ⟨⟨2,0⟩,[2,2],[1]⟩ ∧
    inspect a gaps 2 .buyer .seller 4 =
      some (4,0,some (cash 4),1,some (.fixed 1),some (.fixed 1),some .pass) ∧
    ask a book 2 .seller 4 = some .insufficient ∧
    read a gaps (atPos 3) = some ⟨⟨1,0⟩,[2],[2,1]⟩ ∧
    read a gaps (atPos 4) = some ⟨⟨2,0⟩,[1,2],[2]⟩ ∧
    read a gaps (atPos 5) = some ⟨⟨1,0⟩,[1],[2,2]⟩ ∧
    inspect a gaps 5 .buyer .seller 1 =
      some (1,0,some (cash 1),4,some (.fixed 4),some (.fixed 4),some .pass) ∧
    ask a gaps 6 .buyer 1 = some .pass ∧ ask a gaps 6 .buyer 2 = some .insufficient ∧
    ask a gaps 7 .buyer 1 = some .insufficient ∧ ask a gaps 7 .seller 1 = some .pass ∧
    read a gaps (atPos 8) = some second := by
  repeat' first | apply And.intro | rfl




def middle := journal [takeAt 1 (part [2]),takeAt 2 (pay 2)]
def cheaperLast : Table := {pre with prices:=[2,2,1]}
def cheaperNext : Table := {pre with prices:=[1,2,2]}
def advance3 := journal [takeAt 1 (part [2]),takeAt 2 (pay 3)]
theorem matching :
    read pre middle (atPos 2) = some ⟨⟨1,2⟩,[1],[2,2]⟩ ∧
    ask pre middle 2 .buyer 1 = some .insufficient ∧
    choose pre middle (atPos 2) .seller .author .suspend 1 = some .allowed ∧
    choose pre middle (atPos 2) .seller .author .abandon 2 = some .excluded ∧
    ask cheaperLast advance3 2 .buyer 1 = some .insufficient ∧
    ask cheaperNext advance3 2 .buyer 1 = some .pass ∧
    choose pre book (atPos 3) .seller .author .abandon 1 = some .allowed ∧
    choose pre book (atPos 4) .seller .author .abandon 1 = some .excluded ∧
    ask pre book 4 .buyer 1 = some .insufficient ∧
    ask pre book 5 .buyer 1 = some .pass := by
  repeat' first | apply And.intro | rfl

def late : Table := {a with base:={a.base with due:=atPos 1}}
def blocked : Table :=
  {a with base:={a.base with rules:={suspend:={mandatory:=some 0}}}}

theorem notARight :
    inspect late book 1 .buyer .seller 2 =
      some (2,0,some (cash 2),3,some (.deferred 5),some (.deferred 5),some .early) ∧
    inspect (table .afterAll) book 1 .buyer .seller 2 =
      some (2,0,some (cash 2),3,some (.deferred 5),some (.deferred 5),some .early) ∧
    inspect pre book 1 .buyer .seller 2 =
      some (2,0,some (cash 2),3,none,none,some .pass) ∧
    inspect blocked book 1 .buyer .seller 2 =
      some (2,0,some (cash 2),3,some (.fixed 0),some (.fixed 3),some .pass) ∧
    choose blocked book (atPos 1) .buyer .author .suspend 1 = some .excluded := by
  repeat' first | apply And.intro | rfl

def worker := giveAt 1 (part [1,2,3])
def client := giveAt 1 (pay 5)
def workFirst : Tape := [proposal worker,takeAt 3 worker.what,takeAt 4 (pay 1)]
def payFirst : Tape := [proposal client,takeAt 3 client.what,takeAt 4 (part [1])]
theorem changedOrder :
    lead pre (terms 72) workFirst .seller true worker = some .reversed ∧
    lead pre (terms 72) workFirst .seller false worker = none ∧
    lead a (terms 72) workFirst .seller true worker = some .regular ∧
    lead a (terms 72) payFirst .buyer true client = some .reversed ∧
    lead a (terms 72) payFirst .buyer false client = none ∧
    lead pre (terms 72) payFirst .buyer true client = some .regular ∧
    lead pre (terms 72) payFirst .seller true client = none ∧
    read pre (journal workFirst) (atPos 2) = some ⟨⟨0,0⟩,[],[2,1,2]⟩ ∧
    read a (journal payFirst) (atPos 2) = some ⟨⟨0,0⟩,[],[2,1,2]⟩ ∧
    ask pre (journal workFirst) 2 .seller 5 = some .insufficient ∧
    ask a (journal payFirst) 2 .buyer 3 = some .insufficient ∧
    choose a (journal workFirst) (atPos 2) .buyer .author .suspend 5 = none ∧
    ask pre (journal workFirst) 3 .seller 5 = some .pass ∧
    ask a (journal payFirst) 3 .buyer 3 = some .pass ∧
    ask pre (journal workFirst) 4 .seller 5 = some .amount ∧
    ask a (journal payFirst) 4 .buyer 3 = some .amount := by
  repeat' first | apply And.intro | rfl

theorem afterReversal (n : Nat) :
    (ask pre (journal workFirst) 4 .seller n = some .pass ↔ 0 < n ∧ n ≤ 4) ∧
    (ask a (journal payFirst) 4 .buyer n = some .pass ↔ 0 < n ∧ n ≤ 2) := by
  have f : Facts pre (journal workFirst) (atPos 4) ⟨⟨3,1⟩,[2,1,2],[]⟩ :=
    (read_iff ..).mp rfl
  have g : Facts a (journal payFirst) (atPos 4) ⟨⟨1,5⟩,[2],[1,2]⟩ :=
    (read_iff ..).mp rfl
  simp only [ask,TierPrice.demand]
  rw [wholePrice f rfl,wholeWork g rfl]
  change (((true = true ∨ n = 5) ∧ 0<n ∧ true=true ∧ 1+n ≤ 5) ↔ _) ∧
    (((true = true ∨ n = 3) ∧ 0<n ∧ true=true ∧ 1+n ≤ 3) ↔ _)
  simp only [true_or,eq_self_iff_true,true_and]
  omega



def indiv (s : Sequence) : Table :=
  ⟨contract {work 2 with object:=.thing 8} 3 s false,[1,2]⟩
def gotThing := sent (indiv .advance).order.lot 2 101 (atPos 3)
def gotCash := sent (cash 3) 3 201 (atPos 3)
def single (s : Sequence) : Table := ⟨contract (work 3) 5 s false,[2,1,2]⟩

theorem fullWithoutDivision :
    TierPrice.read (indiv .advance) [gotThing] (atPos 5) = none ∧
    TierPrice.read (indiv .calendar) [gotCash] (atPos 5) = none ∧
    Package.court .accepted (indiv .advance).book {} [gotThing] (atPos 5) {}
      (priceClaim (indiv .advance).order 3) = some .pass ∧
    Package.court .accepted (indiv .calendar).book {} [gotCash] (atPos 5) {}
      (goodsClaim (indiv .calendar).order 2) = some .pass ∧
    ask (indiv .advance) (.ordered [gotThing]) 5 .seller 3 = some .pass ∧
    ask (indiv .calendar) (.ordered [gotCash]) 5 .buyer 2 = some .pass ∧
    parts (indiv .advance) [gotThing] (atPos 5) = none ∧
    ask (indiv .calendar) (.ordered [gotCash]) 5 .buyer 1 = none ∧
    read (single .calendar) (.ordered tape) (atPos 1) = none ∧
    read (single .calendar) book (atPos 1) = none ∧
    lead (single .advance) (terms 72) workFirst .seller true worker = some .reversed ∧
    lead (single .calendar) (terms 72) payFirst .buyer true client = some .reversed ∧
    ask (single .advance) (journal workFirst) 2 .seller 5 = some .insufficient ∧
    ask (single .calendar) (journal payFirst) 2 .buyer 3 = some .insufficient ∧
    ask (single .advance) (journal workFirst) 3 .seller 5 = some .pass ∧
    ask (single .calendar) (journal payFirst) 3 .buyer 3 = some .pass ∧
    ask (single .calendar) (journal payFirst) 3 .buyer 2 = none ∧
    choose (single .calendar) (journal workFirst) (atPos 3) .buyer .author .suspend 1 = none ∧
    read (single .advance) (journal workFirst) (atPos 4) = none := by
  repeat' first | apply And.intro | rfl

def noParts := {a with base:={a.base with supply:={a.base.supply with provisions:=[]}}}
def noCash := {a with base:={a.base with divisiblePrice:=false}}
def voluntary := {noParts with base:={noParts.base with voluntaryPieces:=[101]}}
def pulse := {a with base:={a.base with daily:=[(4,1)]}}
def reused (x : Item Act) := {x with uid:=101}
def wrong : Piece := {part [1] with delivery:={(part [1]).delivery with recipient:=23}}

theorem attackLedger :
    read a (journal [takeAt 1 (part [1,1])]) (atPos 1) = none ∧
    read a (journal [takeAt 1 (part [1]),takeAt 2 (part [1])]) (atPos 2) = none ∧
    read a (journal [takeAt 1 (part [0])]) (atPos 1) = none ∧
    read a (journal [takeAt 1 (part [4])]) (atPos 1) = none ∧
    read a (journal [takeAt 1 {part [1] with ids:=[1,2]}]) (atPos 1) = none ∧
    read a (journal [takeAt 1 {pay 1 with ids:=[1]}]) (atPos 1) = none ∧
    read a (journal [takeAt 1 wrong]) (atPos 1) = none ∧
    read a (journal [takeAt 1 (part [1]),reused (takeAt 2 (pay 1))]) (atPos 2) = none ∧
    read a (journal [takeAt 1 (part [1]),{takeAt 2 (pay 1) with time:=atPos 1}]) (atPos 2) = none ∧
    read a (journal [undo 1 2,takeAt 2 (part [1])]) (atPos 2) = none ∧
    read a (journal [takeAt 1 (part [2]),undo 2 1,undo 3 1]) (atPos 3) = none ∧
    read a (journal [takeAt 1 (pay 1),{undo 2 1 with deal:=18}]) (atPos 2) = none ∧
    read a (journal [proposal worker,undo 2 1]) (atPos 2) = none ∧
    read a (journal [takeAt 1 (pay 4),takeAt 2 (pay 2)]) (atPos 2) = none ∧
    read pulse (journal [takeAt 1 (part [1]),undo 2 1,takeAt 3 (part [3])]) (atPos 3) = none := by
  repeat' first | apply And.intro | rfl

theorem attackTerms :
    read {a with prices:=[2,0,3]} book (atPos 1) = none ∧
    read {a with prices:=[2,1,1]} book (atPos 1) = none ∧
    read {a with prices:=[2,3]} book (atPos 1) = none ∧
    read {a with base:={a.base with conversion:=.uniform}} book (atPos 1) = none ∧
    read {a with base:={a.base with cash:={cash 5 with debtor:=23}}} book (atPos 1) = none ∧
    read noParts book (atPos 1) = none ∧
    read voluntary book (atPos 1) = some first ∧
    read voluntary book (atPos 2) = none ∧
    read noCash book (atPos 1) = none ∧
    read a (.named [] stream) (atPos 2) = some second ∧
    read a (.named [] stream) (atPos 3) = none ∧
    read a (.named [] payFirst) (atPos 3) = some ⟨⟨0,5⟩,[],[2,1,2]⟩ ∧
    court a book (atPos 2) {priceClaim a.order 3 with against:=23} = some .wrongParty ∧
    court a book (atPos 5) {goodsClaim a.order 1 with key:=72} = some .wrongParty := by
  repeat' first | apply And.intro | rfl



theorem nonUnique (r : Remedy) :
    Maximum a book (atPos 4) r 1 ∧ Maximum a gaps (atPos 2) r 1 ∧
    (read a book (atPos 4)).map (fun y => TierPrice.total y.kept) = some 3 ∧
    (read a gaps (atPos 2)).map (fun y => TierPrice.total y.kept) = some 4 := by
  cases r <;> unfold Maximum <;> repeat' first | apply And.intro | rfl | decide

end Dogma.Exchange.Batch.StagePrices.Tests
