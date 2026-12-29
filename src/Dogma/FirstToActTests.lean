import Dogma.FirstToActRights

set_option autoImplicit false
namespace Dogma.FirstToAct.Tests
open ExchangeTime




def bill (p : Nat) : Bond := ⟨71,63,50,.agreement,1,2,.doAct,.money 1,p⟩
def stock (q : Nat) : Bond := ⟨72,63,50,.agreement,2,1,.doAct,.thing 20,q⟩
def sites : List Standard.Rule := [⟨.term,1⟩]
def old63 (d : Option Nat) : Linked.Contract :=
  ⟨⟨stock 4,⟨bill 100,sites,⟨20,9⟩,[],[],true,true⟩,[],d,14,
     true,true,false,true,.ordinary⟩,true,100,3⟩
def terms (k : Nat) (d : Option Nat) : Draft :=
  ⟨6,some 72,⟨.receive 71 k,.receive 72 0⟩,none,d,3,.ordinary,.uniform⟩
def papers (p q : Nat) (a : Draft) : Papers :=
  ⟨⟨31,63,⟨1,0⟩,⟨a,⟨2,stock q,.inReturn (bill p)⟩⟩⟩,
   ⟨32,63,⟨1,1⟩,⟨a,⟨1,bill p,.inReturn (stock q)⟩⟩⟩,
   ⟨50,63,⟨1,2⟩,⟨31,32,some ⟨2,6⟩⟩⟩⟩
def parts (key : Key) : Instalments.Policy :=
  ⟨true,false,false,[⟨.terms,key,none,none⟩],.citation,.ordinary⟩
def file (p : Papers) (day : Nat) (xs : List Tender := []) : Input :=
  { pact := p, background := true, binding := .yes, now := ⟨day,0⟩, complete := true,
    rows := xs, places := sites, goodsPolicy := parts 72, cashPolicy := parts 71,
    reasonable := some 14 }
def fixed (d : Option Nat) (now : Nat) := file (papers 100 4 (terms 100 d)) now
def loss : EvidenceOfLoss := {facts := ⟨true,7,true,false,false⟩}
def testAt (i : Input) (q : Question) :=
  ask i .explanation .cooperation loss q
def past (i : Input) (w : Way) (n : Nat) := testAt i (.protect .overdue w n)
def datesAt (i : Input) := (read i .explanation).map fun r =>
  (r.first.debtor,r.trigger,r.last,r.period)

theorem price63Change :
    (fixed (some 10) 11).x .cash = Linked.snapshot (old63 (some 10)) ⟨11,0⟩ ∧
    (fixed (some 11) 11).x .cash = Linked.snapshot (old63 (some 11)) ⟨11,0⟩ ∧
    old63 (some 11) = {old63 (some 10) with x := {(old63 (some 10)).x with agreedLast := some 11}} ∧
    choose .cooperation .with328 .explanation (Linked.snapshot (old63 (some 10)) ⟨11,0⟩)
      .decline 4 = true ∧
    choose .cooperation .with328 .explanation (Linked.snapshot (old63 (some 11)) ⟨11,0⟩)
      .decline 4 = false ∧
    datesAt (fixed (some 10) 11) = some (1,100,some 10,none) ∧
    past (fixed (some 10) 11) .decline 4 = some true ∧
    past (fixed (some 11) 11) .decline 4 = some false ∧
    past (fixed (some 11) 12) .decline 4 = some true := by
  repeat' first | apply And.intro | rfl

def plain (d : Option Nat) (now : Nat) := {fixed d now with reasonable := some 5}
def silence := plain none 6
def blank := {silence with reasonable := none}

theorem clocks :
    (silence.x .cash).calls = [] ∧
    testAt (plain none 5) .expired = some false ∧
    datesAt silence = some (1,100,some 5,none) ∧
    testAt silence .expired = some true ∧
    past silence .stop 4 = some true ∧
    past (plain (some 8) 6) .stop 4 = some false ∧
    ask silence .independent .cooperation loss .expired = some false ∧
    ask silence .independent .cooperation loss (.protect .overdue .decline 4) = some false ∧
    testAt blank .expired = none ∧ datesAt blank = some (1,100,none,none) ∧
    testAt {plain (some 5) 6 with reasonable := none} .expired = some true := by
  repeat' first | apply And.intro | rfl

def sale (c : SwapKinds.Clauses) :=
  papers 100 4 {terms 100 none with clauses := c}
def prepaid := sale ⟨.receive 71 100,.receive 72 0⟩
def postpaid := sale ⟨.receive 71 0,.receive 72 4⟩
def symmetric := sale ⟨.receive 71 100,.receive 72 4⟩
def released := sale ⟨.receive 71 0,.receive 72 0⟩
def fallback := sale ⟨.either .outside (.receive 71 100),.receive 72 0⟩
def clauses := sale ⟨.both (.receive 71 20) (.either (.receive 71 70) (.receive 71 40)),
  .receive 72 0⟩
def gated := sale ⟨.both .outside (.receive 71 40),.receive 72 0⟩

theorem notByRole :
    prepaid.paper = postpaid.paper ∧ select prepaid true = some .cash ∧
    select postpaid true = some .goods ∧
    datesAt (file postpaid 15) = some (2,4,some 14,none) ∧
    past (file postpaid 15) .decline 100 = some true ∧
    SwapKinds.assess .required symmetric.paper symmetric.text.clauses = some .sale ∧
    select symmetric true = none ∧ select released true = none ∧
    SwapKinds.assess .influence fallback.paper fallback.text.clauses = some .sale ∧
    select fallback false = none ∧ select fallback true = none ∧
    select gated true = some .cash ∧ select gated false = none ∧
    datesAt (file clauses 4) = some (1,40,some 14,none) ∧
    select (sale ⟨.receive 11 100,.receive 72 0⟩) true = none ∧
    select (sale ⟨.receive 71 101,.receive 72 0⟩) true = none := by
  repeat' first | apply And.intro | rfl

theorem refute :
    ¬ ∀ p : Papers, Assent p →
      SwapKinds.assess .required p.paper p.text.clauses = some .sale →
      select p true = some .cash := by
  intro all
  have impossible := all postpaid ((agreed_iff ..).mp rfl) rfl
  exact noBuyer postpaid true ⟨false,rfl⟩ impossible

def revise (a : Acceptance) := {prepaid with act := {prepaid.act with what := a}}
def shifted := {prepaid with cash := postpaid.cash}
def unproved := {file prepaid 15 with binding := .unknown}

theorem actMatters :
    agreed prepaid = true ∧ shifted.cash.what.text.version = prepaid.text.version ∧
    select shifted true = none ∧
    select (revise {prepaid.act.what with vote := none}) true = none ∧
    select (revise {prepaid.act.what with vote := some ⟨3,6⟩}) true = none ∧
    select (revise {prepaid.act.what with vote := some ⟨2,7⟩}) true = none ∧
    select (revise {prepaid.act.what with cashOffer := 33}) true = none ∧
    select {prepaid with act := {prepaid.act with time := ⟨1,1⟩}} true = none ∧
    author unproved.pact unproved.background = some (.mayAllow 1) ∧
    read unproved .explanation = none ∧ testAt unproved .damages = none := by
  repeat' first | apply And.intro | rfl

def take (b : Bond) (n k : Nat) (a t : Moment) : Tender :=
  ⟨Exchange.sent b n (k+100) a,some ⟨k,b.deal,t,⟨k+100,b.creditor,true⟩⟩⟩
def money (n : Nat) := take (bill 80) n 3 ⟨9,2⟩ ⟨9,3⟩
def goods (n : Nat) := take (stock 100) n 9 ⟨11,1⟩ ⟨11,2⟩
def offered (e : Tender) := {e with reply := none}
def refused (e : Tender) :=
  {e with reply := e.reply.map fun (a : Item Reply) => {a with what := {a.what with took := false}}}
def halfTerms := terms 40 (some 10)
def half (xs : List Tender) (a := halfTerms) :=
  {file (papers 80 100 a) 11 xs with now := ⟨11,2⟩}
def q40 := half [money 40,offered (goods 100)]
def q42 := half [money 42,offered (goods 100)]
def noReceipt := half [offered (money 40)]
def alien := {(money 40) with reply := some ⟨3,63,⟨9,3⟩,⟨103,9,true⟩⟩}
def wrong := {alien with reply := some ⟨3,63,⟨9,3⟩,⟨104,2,true⟩⟩}

theorem receiving :
    noReceipt.tape = [] ∧ datesAt noReceipt = some (1,40,some 10,none) ∧
    past noReceipt .decline 100 = some true ∧
    datesAt (half [refused (money 40)]) = datesAt noReceipt ∧
    datesAt q40 = some (1,40,some 10,some ⟨10,12⟩) ∧
    datesAt (half [money 39]) = some (1,40,some 10,none) ∧
    datesAt (half [alien]) = none ∧ datesAt (half [wrong]) = none ∧
    datesAt (half [money 40,money 40]) = none ∧
    datesAt {q40 with complete := false} = none ∧
    datesAt (half [take (bill 80) 40 3 ⟨9,2⟩ ⟨11,0⟩]) = some (1,40,some 10,some ⟨12,14⟩) ∧
    datesAt (half [money 40] (terms 41 (some 10))) = some (1,41,some 10,none) := by
  repeat' first | apply And.intro | rfl



theorem price63Amount (w : Way) :
    q40.tape = [⟨3,63,⟨9,3⟩,⟨71,1,2,.money 1,40⟩⟩] ∧
    q42.tape = [⟨3,63,⟨9,3⟩,⟨71,1,2,.money 1,42⟩⟩] ∧
    past q40 w 50 = some true ∧ past q40 w 51 = some false ∧
    extent q42 .cash = .part ⟨3800,80⟩ ∧
    past q42 w 47 = some true ∧ past q42 w 48 = some false ∧
    past q42 w 0 = some false ∧ datesAt q42 = datesAt q40 ∧
    past (half [money 40,goods 60]) w 40 = some true ∧
    past (half [money 40,goods 60]) w 41 = some false ∧
    past (half [money 40,refused (goods 60)]) w 50 = some true ∧
    past (half [money 40,goods 100]) w 1 = some false := by
  cases w <;> repeat' first | apply And.intro | rfl

def reasonableOnly (n : Nat) :=
  {half [money n] (terms 40 none) with reasonable := some 10}
def split := half [money 40] {halfTerms with allocation := .split 40 20}
def waiting := half [money 40] {terms 80 (some 10) with change := .waitUntilFull}
def excluded := half [money 40] {halfTerms with change := .excluded}
def risk := {file (papers 80 100 halfTerms) 10 [money 40] with obvious := true}

theorem grounds :
    (reasonableOnly 40).portion .cash = 40 ∧ q40.portion .cash = 80 ∧
    past (reasonableOnly 40) .decline 1 = some false ∧
    testAt (reasonableOnly 40) .damages = some false ∧
    past (reasonableOnly 20) .decline 25 = some true ∧
    past (reasonableOnly 20) .decline 26 = some false ∧
    past split .stop 80 = some true ∧ past split .decline 81 = some false ∧
    past (half [money 40] {halfTerms with allocation := .unknown}) .stop 1 = none ∧
    testAt waiting (.protect .waiting .stop 100) = some true ∧
    testAt waiting (.protect .waiting .decline 100) = some false ∧
    past waiting .decline 51 = some false ∧ past excluded .stop 1 = some false ∧
    past {q40 with lawExcludes := true} .decline 1 = some false ∧
    testAt risk (.protect .threat .decline 50) = some true ∧
    testAt risk (.protect .threat .stop 51) = some false ∧
    past risk .decline 1 = some false ∧ testAt risk .damages = some false ∧
    testAt {risk with obvious := false} (.protect .threat .stop 1) = some false := by
  repeat' first | apply And.intro | rfl

def four := file (papers 10 10 (terms 10 (some 5))) 6
  [take (bill 10) 4 8 ⟨4,0⟩ ⟨4,1⟩]
def post := file postpaid 15 [take (stock 4) 1 8 ⟨4,0⟩ ⟨4,1⟩]
def voluntary := file postpaid 15 [take (bill 100) 80 8 ⟨4,0⟩ ⟨4,1⟩]

theorem reverse (w : Way) :
    past four w 6 = some true ∧ past four w 7 = some false ∧
    datesAt post = some (2,4,some 14,none) ∧
    past post w 75 = some true ∧ past post w 76 = some false ∧
    datesAt voluntary = datesAt post ∧
    past voluntary w 20 = some true ∧ past voluntary w 21 = some false ∧
    datesAt (file postpaid 15 [take (stock 4) 4 8 ⟨5,0⟩ ⟨7,0⟩]) =
      some (2,4,some 14,some ⟨8,10⟩) := by
  cases w <;> repeat' first | apply And.intro | rfl

def obstruction : DefaultTime.Block :=
  ⟨71,63,2,1,⟨9,4⟩,none,.omission .terms true⟩
def blocked := {q40 with obstacles := [obstruction]}
def cured := {q40 with obstacles := [{obstruction with cured := some ⟨11,1⟩}]}
def afterLimit := {q40 with obstacles := [{obstruction with fromTime := ⟨11,1⟩}]}
def prevented := {silence with obstacles := [{obstruction with fromTime := ⟨4,1⟩}]}

theorem cooperation :
    testAt blocked .missed = some true ∧ testAt blocked .creditorLate = some true ∧
    testAt blocked .debtorLate = some false ∧ testAt blocked .delayedAtLimit = some false ∧
    past blocked .stop 1 = some false ∧ past blocked .decline 1 = some false ∧
    ask blocked .explanation .absent loss (.protect .overdue .decline 50) = some true ∧
    testAt blocked .damages = some false ∧ testAt cured .debtorLate = some true ∧
    testAt cured .damages = some false ∧ testAt afterLimit .debtorLate = some false ∧
    testAt afterLimit .damages = some true ∧
    testAt {blocked with readyWithHelp := false} .creditorLate = some false ∧
    testAt {blocked with noOtherWay := false} .debtorLate = some true ∧
    testAt prevented .expired = some true ∧ testAt prevented .debtorLate = some false ∧
    past prevented .decline 4 = some false ∧
    past {prevented with obstacles := [{obstruction with fromTime := ⟨4,1⟩,creditor := 3}]}
      .decline 4 = some true := by
  repeat' first | apply And.intro | rfl

def settled (t : Moment) := half [money 40,take (bill 80) 40 4 ⟨10,2⟩ t]
def lateCash := settled ⟨11,0⟩
def inTime := settled ⟨10,99⟩
def extra : EvidenceOfLoss :=
  ⟨{loss.facts with penaltyClause := true},[⟨29,bill 80,.law,.yes⟩]⟩
def claim (i : Input) (h : EvidenceOfLoss) := ask i .explanation .cooperation h

theorem separate :
    datesAt lateCash = datesAt inTime ∧ testAt inTime .expired = some true ∧
    testAt inTime .missed = some false ∧ testAt inTime .damages = some false ∧
    testAt lateCash .missed = some true ∧ testAt lateCash .debtorLate = some false ∧
    past lateCash .stop 1 = some false ∧ past lateCash .decline 1 = some false ∧
    testAt lateCash .damages = some true ∧ testAt lateCash .penalty = some false ∧
    claim lateCash {loss with facts := {loss.facts with caused := false}} .damages = some false ∧
    claim lateCash {loss with facts := {loss.facts with loss := 0}} .damages = some false ∧
    claim lateCash extra .penalty = some true ∧
    claim lateCash extra (.other 29 .law) = some true ∧
    claim lateCash extra (.other 29 .stipulation) = some false ∧
    claim lateCash extra (.other 30 .law) = some false ∧
    claim post extra (.other 29 .law) = some false ∧
    claim blocked extra (.other 29 .law) = some false ∧
    claim lateCash {extra with facts := {extra.facts with answerable := false}}
      (.other 29 .law) = some false := by
  repeat' first | apply And.intro | rfl



def deferRest := half [money 40] {terms 40 none with change := .waitUntilFull}
def disputed := {extra with measures := ⟨29,bill 80,.law,.no⟩ :: extra.measures}
def postWithDate := papers 100 4 {postpaid.text with cashLast := some 4}

theorem challenges :
    testAt deferRest (.protect .waiting .stop 100) = some true ∧
    testAt deferRest (.protect .waiting .decline 1) = some false ∧
    past deferRest .decline 1 = some false ∧
    claim lateCash disputed (.other 29 .law) = none ∧
    select postWithDate true = some .goods ∧ read (file postWithDate 15) .explanation = none := by
  repeat' first | apply And.intro | rfl

theorem anyAmount (w : Way) (n : Nat) : past q42 w n = some true ↔ 0 < n ∧ n ≤ 47 := by
  have sc : Scope q42 .cash .explanation :=
    ((project_iff q42 .explanation (project q42 .explanation .cash)).mp rfl).1
  have m : Measured q42 .cash := (measured_iff ..).mp rfl
  have k : ∃ day, LimitOf q42 .cash .explanation day ∧ day < q42.now.day :=
    ⟨10,.inl rfl,by decide⟩
  have c : q42.change ≠ .excluded := by decide
  have g : ¬ (DefaultTime.Mora (q42.x .cash).advance ∧ q42.noOtherWay = true) := by
    rintro ⟨⟨_,_,z,h,_⟩,_⟩
    exact List.not_mem_nil z h
  unfold past testAt
  rw [dayAndSize _ _ _ _ _ _ _ sc m rfl]
  rw [and_iff_right k,and_iff_right c,and_iff_right (Or.inr g)]
  change (0 < n ∧ n * 80 ≤ 3800 ∧ (0+n) * 80 ≤ 8000) ↔ _
  omega

end Dogma.FirstToAct.Tests
