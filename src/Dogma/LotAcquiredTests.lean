import Dogma.LotAcquiredSeries
import Dogma.LotAcquiredRight
import Dogma.SecuritiesSequenceTests

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4200000
namespace Dogma.LotAcquired.Tests
open SecurityInKind SecuritiesPerformance.Sequence
open SecuritiesPerformance (Case Lot)
open Cession (Right Share)
open Substitute.Receipt



def tariff (f : Case) (cap := 30) (single := 3) : Scale :=
  ⟨90,52,⟨6,2⟩,⟨f.original.b,54,8,5,cap,single,⟨8,4⟩,.yes⟩⟩

def receive (u : Lot) (n attributed : Nat) : Lot :=
  let x := u.act
  let d : Item Accepted.Decision :=
    ⟨x.raw.delivery.uid + 1,52,x.move.date,⟨2,51,x.raw.delivery.uid,.yes⟩⟩
  {u with act := {x with stage := .accepted d n, raw := {x.raw with attributed := attributed}}}

def rest (id : Key) (day pos : Nat) (n := 1) (who := 2) (deal := 52) : Further :=
  ⟨⟨id+3,deal,⟨day,pos⟩,⟨who,51,id,.yes⟩⟩,n,n,some ⟨day,pos+1⟩⟩

def first (p : Bool) := receive (Trial.a p) 3 3
def sample (p : Bool) (more : List Further := []) : Journal :=
  let f := Trial.file p 6
  ⟨f,tariff f,Trial.stop,[⟨first p,more⟩],[]⟩

def expected (p : Bool) (n left free day : Nat) : Award :=
  ⟨.expense (if p then .pledger (Trial.debt Trial.issue 13).b 3
             else .surety (Trial.debt Trial.issue 13).b 3)
    ⟨54,⟨101,52,⟨day,2⟩,⟨51,3,2,Trial.issue,4⟩⟩,n⟩,
   ⟨Trial.debt Trial.issue left,Trial.debt Trial.issue n 3,54,⟨day,2⟩⟩,free⟩

def initialReport (p : Bool) : Report :=
  ⟨⟨Trial.debt Trial.issue 10,3,[expected p 3 10 3 6]⟩,2,1,0,8,15,15⟩

def lateReport (p : Bool) : Report :=
  ⟨⟨Trial.debt Trial.issue 9,2,[expected p 3 10 3 6,expected p 1 9 2 7]⟩,2,0,0,8,20,10⟩

theorem threeThenOne (p : Bool) :
    read (Trial.file p 6) Trial.stop [first p] = none ∧
    evaluate (sample p) = some (initialReport p) ∧
    evaluate (sample p [rest 101 7 2]) = some (lateReport p) := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem exact (p : Bool) (v : Report) : Account (sample p) v ↔ v = initialReport p := by
  rw [←evaluate_iff,(threeThenOne p).2.1,Option.some.injEq,eq_comm]

def brief (j : Journal) := (evaluate j).map fun v =>
  (v.book.awards.map (fun a => (a.share.acquired.b.units,a.share.prior.b.units,a.share.atDate)),
   v.book.balance.b.units,v.book.room,v.stockLeft,v.pending,v.unapplied,v.equivalent,v.freeMoney)

def replaceFirst (j : Journal) (u : Lot) : Journal := {j with batches := [⟨u,[]⟩]}

theorem allocated (p : Bool) :
    let j := sample p
    brief (replaceFirst j (receive (Trial.a p) 3 2)) =
      some ([(2,11,⟨6,2⟩)],11,4,2,1,1,10,20) ∧
    evaluate (replaceFirst j (receive (Trial.a p) 3 4)) = none ∧
    evaluate (replaceFirst j (receive (Trial.a p) 3 0)) = none ∧
    evaluate (replaceFirst j (Trial.a p)) = none ∧
    evaluate (replaceFirst j (receive (Trial.a p) 4 3)) = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl




def complex (p : Bool) (more : List Further) : Journal :=
  let old := Trial.file p 11
  let debt := Trial.debt Trial.issue 23
  let deed := if p then Deed.lien ⟨54,51,3⟩ .yes ⟨3,0⟩ ⟨8,4⟩ else old.cover.deed
  let f := {old with
    original := debt, cover := {old.cover with secured := debt.b, deed := deed},
    grant := {old.grant with what := {old.grant.what with debt := debt.b}},
    stock := {old.stock with available := 10},
    prior := [Trial.own 81 5 1 1,Trial.own 82 7 1 2,Trial.own 83 7 2 3,Trial.own 84 9 1 2]}
  ⟨f,tariff f 55 5,⟨9,1⟩,[⟨Trial.lot p 5 6 101,[]⟩,⟨receive (Trial.lot p 4 8 111) 3 3,more⟩],[]⟩

theorem changed (p : Bool) :
    let j := complex p []
    let k := complex p [rest 111 8 4]
    read j.file j.cut j.lots = none ∧
    brief j = some ([(5,17,⟨6,2⟩),(3,9,⟨8,2⟩)],7,3,1,1,0,40,15) ∧
    brief k = some ([(5,17,⟨6,2⟩),(3,9,⟨8,2⟩),(1,8,⟨8,4⟩)],6,2,1,0,0,45,10) ∧
    evaluate (complex p [rest 111 8 4 1 3]) = none ∧
    evaluate (complex p [rest 111 8 4 1 2 99]) = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

theorem mixed (p : Bool) :
    let j := sample p [rest 101 7 2]
    let inter := fun n => {j with file := {j.file with prior := [Trial.own 80 7 1 n]}}
    brief (inter 2) = some ([(3,10,⟨6,2⟩),(1,7,⟨7,2⟩)],7,2,2,0,0,20,10) ∧
    brief (inter 9) = some ([(3,10,⟨6,2⟩),(1,0,⟨7,2⟩)],0,2,2,0,0,20,10) ∧
    evaluate (inter 10) = none ∧
    evaluate {j with file := {j.file with prior := [Trial.own 80 7 2 2]}} = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

def limited (n m : Nat) (more : List Further := []) : Journal :=
  let j := sample false more
  let doc := Deed.surety {Trial.paper 3 with totalPaymentLimit := some n} .inKind
  {j with scale := tariff j.file m, file := {j.file with cover := {j.file.cover with deed := doc}}}

theorem monetary :
    brief (limited 15 15) = some ([(3,10,⟨6,2⟩)],10,3,2,1,0,15,0) ∧
    evaluate (limited 14 14) = none ∧ evaluate (limited 14 15) = none ∧
    evaluate (limited 19 19 [rest 101 7 2]) = none ∧
    brief (limited 20 20 [rest 101 7 2]) =
      some ([(3,10,⟨6,2⟩),(1,9,⟨7,2⟩)],9,2,2,0,0,20,0) := by
  repeat' first | apply And.intro | rfl

theorem clockAndCap (p : Bool) :
    let j := sample p
    let k := sample p [rest 101 7 2]
    let f := j.file
    evaluate {j with cut := ⟨6,2⟩} = none ∧
    evaluate {j with cut := ⟨6,3⟩} = some (initialReport p) ∧
    evaluate {k with cut := ⟨7,2⟩} = none ∧
    evaluate {k with cut := ⟨7,3⟩} = some (lateReport p) ∧
    evaluate {j with scale := {j.scale with time := ⟨6,3⟩}} = none ∧
    evaluate {k with scale := {j.scale with what := {j.scale.what with untilTime := ⟨7,1⟩}}} = none ∧
    evaluate {j with scale := tariff f 30 2} = none ∧
    evaluate {j with scale := {j.scale with what := {j.scale.what with price := 0}}} = none ∧
    evaluate {j with file := {f with stock := {f.stock with available := 3}}} = none ∧
    evaluate {j with file := {f with cover := {f.cover with limits := {divisible := false}}}} = none ∧
    evaluate {j with file := {f with cover := {f.cover with limits :=
      {divisible := true, greaterBurden := true}}}} = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

theorem attacks (p : Bool) :
    let j := sample p
    let f := j.file
    let u := first p
    let e := rest 101 7 2
    let duplicate := {e with decision := {e.decision with uid := 102}}
    evaluate (sample p [duplicate]) = none ∧
    evaluate (sample p [rest 101 6 2]) = none ∧
    evaluate (sample p [rest 101 7 2 2]) = none ∧
    evaluate (sample p [rest 111 7 2]) = none ∧
    evaluate {sample p [e] with reserved := [104]} = none ∧
    evaluate {j with scale := {j.scale with what := {j.scale.what with
      debt := {f.original.b with source := 77}}}} = none ∧
    evaluate {j with file := {f with grant := {f.grant with what :=
      {f.grant.what with debt := {f.original.b with debtor := 4}}}}} = none ∧
    evaluate (replaceFirst j {u with act := {u.act with stage := .handed}}) = none ∧
    evaluate (replaceFirst j {u with record := {u.record with
      what := {u.record.what with purpose := .cede 51}}}) = none ∧
    evaluate (replaceFirst j {u with record := {u.record with
      what := {u.record.what with units := 3}}}) = none ∧
    evaluate (replaceFirst j (receive (Trial.lot p 4 6 101 4) 3 3)) = none ∧
    evaluate {j with batches := [⟨u,[]⟩,⟨u,[]⟩]} = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



theorem crossLot (p : Bool) :
    let j := sample p
    let a : Batch := ⟨first p,[rest 101 7 2 2]⟩
    let b : Batch := ⟨receive (Trial.b p) 1 1,[]⟩
    let bad := {j with batches := [a,b]}
    let good := {j with batches := [⟨first p,[rest 101 7 2]⟩,⟨Trial.b p,[]⟩]}
    SecuritiesPerformance.registered bad.lots = accepted bad.acts ∧
    (ledger bad.file bad.scale bad.cut 0 bad.acts).isSome = true ∧
    evaluate bad = none ∧
    brief good = some ([(3,10,⟨6,2⟩),(1,9,⟨7,2⟩),(2,7,⟨8,2⟩)],7,0,0,0,0,30,0) := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



def other (n : Nat) (c := 3) : Right :=
  ⟨⟨70,74,73,.agreement,9,c,.doAct,.money 7,n⟩,.ordinary,⟨⟨11,0⟩,none,none⟩⟩

def contract (n : Nat) : Closing.Assignment :=
  ⟨other 130,⟨101,74,70,9,3,2,⟨6,1⟩⟩,⟨3,2,true,true,n⟩,{},
    ⟨false,false,0,⟨false,false⟩,none,⟨false,false⟩⟩⟩

def tender (p : Bool) (wholeRight : Bool) (n : Nat) : Tender :=
  let g := Trial.file p 6
  let d := Trial.debt Trial.issue (if wholeRight then 1 else 13)
  let f := {g with
    original := d, cover := {g.cover with secured := d.b},
    grant := {g.grant with what := {g.grant.what with debt := d.b}},
    stock := {g.stock with bookEntrySecurity := .no, available := 130}}
  let x := if wholeRight then (Trial.lot p 1 6 101).act else (first p).act
  ⟨f,tariff f,Trial.stop,⟨91,52,⟨2,0⟩,⟨d.b,other 130,if wholeRight then 130 else 10,.yes⟩⟩,
    x,contract n⟩

def both (p : Tender) := (deliver p).map fun v =>
  (v.1.acquired,v.1.prior,v.1.atDate,v.2.share.acquired,v.2.share.prior,v.2.share.atDate,v.2.free)

theorem separateRights (p : Bool) :
    deliver (tender p false 40) =
      some (⟨other 90,other 40 2,101,⟨6,1⟩⟩,expected p 3 10 3 6) ∧
    both (tender p true 130) = some (other 130 2,other 0,⟨6,1⟩,Trial.debt Trial.issue 1 3,
      Trial.debt Trial.issue 0,⟨6,2⟩,5) ∧
    assign (contract 129) = some ⟨other 1,other 129 2,101,⟨6,1⟩⟩ ∧
    deliver (tender p true 129) = none ∧
    deliver (tender p false 30) = none ∧ deliver (tender p false 130) = none := by
  cases p <;> repeat' first | apply And.intro | rfl

theorem substitution (p : Bool) :
    let q := tender p false 40
    let a := q.contract
    let renamed := {a with right := {a.right with b := {a.right.b with source := 173}}}
    (assign renamed).isSome = true ∧
    deliver {q with contract := renamed} = none ∧
    deliver {q with contract := {a with move := {a.move with date := ⟨6,2⟩}}} = none ∧
    deliver {q with contract := {a with facts := {ban := true}}} = none ∧
    deliver {q with contract := {a with bargain := {a.bargain with willGive := false}}} = none ∧
    deliver {q with file := {q.file with stock := {q.file.stock with disposal := .unknown}}} = none ∧
    deliver {q with file := {q.file with stock := {q.file.stock with bookEntrySecurity := .yes}}} = none ∧
    deliver {q with terms := {q.terms with what := {q.terms.what with face := 8}}} = none ∧
    deliver {q with cut := ⟨6,2⟩} = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



def another (acct : Key) : SecuritiesPerformance.Request :=
  let b : Bond := ⟨151,152,153,.agreement,11,12,.doAct,.right 70,8⟩
  let fromAccount : SecuritiesPerformance.Wallet := ⟨acct,4⟩
  let toAccount : SecuritiesPerformance.Wallet := ⟨172,12⟩
  let f : Case := ⟨.direct,⟨.lien ⟨154,151,4⟩ .yes ⟨3,0⟩ ⟨9,0⟩,b,.right 70,5,{divisible := true}⟩,
    ⟨b,.ordinary,⟨⟨4,1⟩,none,none⟩⟩,⟨1,0⟩,some ⟨4,2⟩,
    ⟨154,152,⟨3,0⟩,⟨b,4,.pledger,.contract .yes,5,⟨.yes,.yes⟩,[],.yes⟩⟩,
    ⟨70,.yes,fromAccount,toAccount,⟨5,1⟩,5,.yes,.yes⟩,[]⟩
  let u : Lot :=
    ⟨⟨⟨154,152,151,11,12,4,⟨7,2⟩⟩,⟨154,⟨201,152,⟨7,1⟩,⟨151,4,12,.right 70,5⟩⟩,5⟩,
       ⟨7,0⟩,.accepted ⟨202,152,⟨7,2⟩,⟨12,151,201,.yes⟩⟩ 5,
       ⟨201,154,11,.pledger,.yes⟩,.yes,.yes,some ⟨7,3⟩⟩,
     ⟨203,152,⟨7,1⟩,⟨201,70,.pay 151,fromAccount,toAccount,5,.yes,.yes⟩⟩⟩
  .securities f [u]

theorem otherParty (p : Bool) :
    let j := sample p [rest 101 7 2]
    (result ⟨Trial.stop,[another 71],[]⟩).isSome = true ∧
    together j [another 71] = none ∧
    (together j [another 171]).map (fun pair =>
      (pair.1,pair.2.map fun b => (b.balance.b.key,b.balance.b.creditor,b.balance.b.units,
        b.awards.map (fun z => (z.share.acquired.b.creditor,z.share.acquired.b.units))))) =
      some (lateReport p,[(151,12,3,[(4,5)])]) := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl



theorem dateAttack (p : Bool) :
    let f := Trial.file p 6
    let g := {f with original := {f.original with terms := {f.original.terms with due := ⟨9,0⟩}}}
    let j : Journal := ⟨f,tariff f 30 4,Trial.stop,[⟨Trial.a p,[]⟩],[]⟩
    (evaluate j).map Report.book = read f Trial.stop [Trial.a p] ∧
    (evaluate j).isSome = true ∧
    (read g Trial.stop [Trial.a p]).isSome = true ∧ evaluate {j with file := g} = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

theorem limit (p : Bool) :
    let f := Trial.file p 3
    let j := sample p
    let g := {f with stock := {f.stock with available := 4}}
    let j' := {j with file := g}
    brief j' = some ([(3,10,⟨6,2⟩)],10,0,0,1,0,15,15) ∧
    evaluate {sample p [rest 101 7 2] with file := g} = none ∧
    evaluate {j with file := {j.file with defaultAt := none}} = none ∧
    evaluate (replaceFirst j {first p with act := {(first p).act with known := none}}) = none := by
  cases p <;> dsimp only <;> repeat' first | apply And.intro | rfl

end Dogma.LotAcquired.Tests
