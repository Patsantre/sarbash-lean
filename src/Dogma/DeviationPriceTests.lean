import Dogma.DeviationPriceLoss
import Dogma.DeviationPriceFine



set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice.Tests
open DeviationBasis Redress.ExchangeFile

def order : Batch.Order := {Batch.Trials.sale 100 1 with due := ⟨5,9⟩}
def base : Story := ⟨2016,953,order,[],⟨6,5⟩,true⟩
def harm : Harm := ⟨70,7,7,1,0,12,4,true,⟨6,0⟩,⟨6,1⟩,⟨6,3⟩⟩
def note : Item Exit := ⟨31,7,⟨6,2⟩,⟨1,0,8⟩⟩
def paid (m : Nat) : Item Delivery := ⟨32,7,⟨6,3⟩,⟨70,0,1,.money 1,m⟩⟩
def delivered (m : Nat) := sent order.lot m 33 ⟨6,4⟩
def cured : Story := {base with xs := [paid 4,delivered 100]}
def strict := uniform .both .binding
def free := uniform .both .waivable

def file (h : Story) (terms : List (Source × Clause) := []) (vs := [strict]) : File :=
  let rows : Register := terms.map fun c =>
    ⟨h.point,c.1,if c.1 == .statute then 10 else 20,.term c.2⟩
  ⟨rows ++ [⟨h.point,.statute,10,.complete .second⟩,⟨h.point,.contract,20,.complete .second⟩,
    ⟨h.point,.statute,10,.complete .third⟩,⟨h.point,.contract,20,.complete .third⟩],
    vs.map fun v => (h.point,v)⟩

def liftSale : Source × Clause := (.contract,.court .seller .lift)
def retain : Source × Clause := (.statute,.court .seller .retain)
def before (h : Story) (x : Harm) (d : File) :=
  (together d h note x 100).map fun row =>
    (row.2.1.outcome,match row.2.2.outcome with | .trial _ a => a | _ => none)
def response (r : Nat) (link := true) :=
  Result.response (some .reserved) (some r) (some link)



theorem paymentHistory :
    paid 4 = sent (duty (original base) harm) 4 32 ⟨6,3⟩ ∧
    Trace.ordered cured.xs = true ∧
    volume order.lot cured.cut cured.xs = 100 ∧ volume order.cash cured.cut cured.xs = 0 ∧
    volume (duty (original cured) harm) cured.cut cured.xs = 4 ∧
    Batch.atEntry order cured.xs (paid 4) = false ∧ Batch.totals order cured.xs cured.cut = none ∧
    before cured harm (file cured) = [(response 8,none)] ∧
    before cured harm (file cured [liftSale]) = [(response 8,none)] := by
  repeat' first | apply And.intro | rfl

def losses (h : Story) (n : Nat) (terms : List (Source × Clause) := []) :=
  lossCase (file h terms) h note harm n

theorem recovered :
    losses cured 100 = [(strict,response 8,some .pass)] ∧
    losses cured 100 [liftSale] = [(strict,response 8,some .pass)] ∧
    losses cured 101 [liftSale] = [(strict,response 8,some .amount)] ∧
    losses cured 100 [(.contract,.loss .exclude)] = [(strict,response 8 false,some .pass)] ∧
    lossCase (file cured) cured note {harm with received := 0} 100 =
      [(strict,.response (some .reserved) none none,none)] := by
  repeat' first | apply And.intro | rfl



def fine : Assessment :=
  let finding : Redress.Fault.Finding := ⟨⟨6,1⟩,.yes⟩
  let f : Redress.Fault.File := ⟨Redress.Fault.Trials.info true,⟨order.lot,⟨6,0⟩,.missing⟩,
    finding,none,⟨finding,finding⟩,[],some ⟨6,1⟩⟩
  ⟨70,⟨order.lot,.delay,⟨1,0⟩,none,.money 1,⟨.contract,⟨0,1200,none⟩⟩⟩,f,⟨6,1⟩⟩

def sanction := Forfeit.debt fine.title 70 12
def stay := fullStay base note
def combined (h : Story) (n : Nat) (s := stay) (terms : List (Source × Clause) := []) :=
  fineCase (file h terms) h fine s n

theorem penalty :
    liability cured fine = .yes ∧
    Forfeit.bill (ledger cured fine) (fun _ => true) 1 = some 120000 ∧
    assess cured fine = some sanction ∧
    paid 4 = sent sanction 4 32 ⟨6,3⟩ ∧
    Batch.reserved order (primary sanction cured.xs) cured.cut .seller stay = some 0 ∧
    (balance order.lot cured.cut cured.xs).openAmount = 0 ∧
    combined cured 100 = [(strict,some (sanction,8,some .pass))] ∧
    combined cured 100 stay [liftSale] = [(strict,some (sanction,8,some .pass))] ∧
    combined cured 101 stay [liftSale] = [(strict,some (sanction,8,some .amount))] := by
  repeat' first | apply And.intro | rfl



def bothPaid (uid : Key) : Story :=
  {cured with xs := cured.xs ++ [sent order.cash 4 uid ⟨6,5⟩], cut := ⟨6,6⟩}

theorem oneNumber :
    Trace.ordered (bothPaid 32).xs = false ∧
    Batch.totals order (primary sanction (bothPaid 32).xs) ⟨6,6⟩ = some ⟨100,4⟩ ∧
    combined (bothPaid 32) 96 stay [liftSale] = [(strict,none)] ∧
    losses (bothPaid 32) 96 [liftSale] = [(strict,.response (some .unchanged) none none,none)] ∧
    Trace.ordered (bothPaid 34).xs = true ∧
    combined (bothPaid 34) 96 stay [liftSale] = [(strict,some (sanction,8,some .pass))] ∧
    combined (bothPaid 34) 97 stay [liftSale] = [(strict,some (sanction,8,some .amount))] ∧
    losses (bothPaid 34) 96 = [(strict,response 8,some .pass)] ∧
    losses (bothPaid 34) 100 = [(strict,response 8,some .amount)] := by
  repeat' first | apply And.intro | rfl



def remitted (n : Nat) := {cured with xs := [paid n,delivered 100]}
def pending := {cured with cut := ⟨6,3⟩}
def shortage := {cured with xs := [paid 4,delivered 40]}

theorem changeAmount :
    combined (remitted 12) 100 = [(strict,some (sanction,0,some .pass))] ∧
    combined (remitted 13) 100 = [(strict,none)] ∧
    combined pending 100 stay [liftSale] = [(strict,some (sanction,8,some .suspension))] ∧
    losses pending 100 [liftSale] = [(strict,response 8,some .suspension)] ∧
    combined shortage 40 = [(strict,some (sanction,8,some .pass))] ∧
    combined shortage 41 stay [liftSale] = [(strict,some (sanction,8,some .suspension))] := by
  repeat' first | apply And.intro | rfl



def shortStay : Stay := some ⟨note,35⟩
def cap35 : Source × Clause := (.statute,.measure .suspend (.capAt 35))

theorem departure :
    combined shortage 41 shortStay [cap35] = [(strict,some (sanction,8,some .insufficient))] ∧
    combined shortage 41 shortStay [cap35,liftSale] = [(strict,some (sanction,8,some .pass))] ∧
    combined shortage 65 shortStay [cap35,liftSale] = [(strict,some (sanction,8,some .pass))] ∧
    combined shortage 66 shortStay [cap35,liftSale] =
      [(strict,some (sanction,8,some .suspension))] ∧
    fineCase (file shortage [cap35,liftSale,retain] [strict,free]) shortage fine shortStay 41 =
      [(strict,some (sanction,8,some .insufficient)),(free,some (sanction,8,some .pass))] ∧
    combined shortage 41 stay [cap35,liftSale] = [(strict,some (sanction,8,none))] := by
  repeat' first | apply And.intro | rfl

def withPayment (x : Item Delivery) : Story := {cured with xs := [x,delivered 100]}
def sameTime := withPayment {paid 4 with time := note.time}
def sameNotice := withPayment {paid 4 with uid := note.uid}
def tooEarly := withPayment {paid 4 with time := fine.assessed}
def misdirected := withPayment {paid 4 with what := {(paid 4).what with recipient := 9}}
def unrelated := withPayment {paid 4 with what := {(paid 4).what with forKey := 71}}
def asOf := {cured with cut := ⟨6,2⟩}

theorem badRows :
    combined sameTime 100 = [(strict,none)] ∧
    combined sameNotice 100 = [(strict,none)] ∧
    combined tooEarly 100 = [(strict,none)] ∧
    combined misdirected 100 = [(strict,none)] ∧
    combined unrelated 100 = [(strict,none)] ∧
    combined asOf 100 = [(strict,some (sanction,12,some .suspension))] ∧
    fineCase (file asOf) cured fine stay 100 = [] ∧
    fineCase ⟨(file asOf [liftSale]).rows,[(cured.point,strict)]⟩ cured fine stay 100 =
      [(strict,some (sanction,8,none))] := by
  repeat' first | apply And.intro | rfl

def timely : Story := {cured with xs := [sent order.lot 100 33 order.due,paid 4]}
def excused := {fine with facts := {fine.facts with wrongful := ⟨⟨6,1⟩,.no⟩}}
def wrong := {fine with title := {fine.title with obligation := order.cash}}
def lower := {fine with title := {fine.title with chosen := ⟨.contract,⟨0,1000,none⟩⟩}}
def plain := {cured with xs := [delivered 100]}

theorem challenge :
    liability cured excused = .no ∧ assess cured excused = none ∧
    DeviationBasis.hearing (file plain) plain strict (afterHold plain note 100) = some .pass ∧
    assess cured wrong = none ∧ assess timely fine = none ∧
    assess cured {fine with key := 8} = none ∧
    assess cured {fine with assessed := ⟨6,6⟩} = none ∧
    fineCase (file cured) cured lower stay 100 =
      [(strict,some (Forfeit.debt lower.title 70 10,6,some .pass))] ∧
    losses timely 100 = [(strict,.response (some .unchanged) none none,none)] := by
  repeat' first | apply And.intro | rfl


def later : Assessment :=
  let row : Redress.Fault.Finding := ⟨⟨6,4⟩,.yes⟩
  {fine with facts := {fine.facts with
    grade := some (⟨6,1⟩,.simple)
    review := ⟨row,row⟩,close := none}}

theorem lateConflict :
    liability cured later = .yes ∧
    Redress.Fault.resolve .business .text later.facts cured.cut = .inconsistent ∧
    assess cured later = none ∧
    fineCase (file cured) cured later stay 100 = [(strict,none)] := by
  repeat' first | apply And.intro | rfl



theorem allAmounts (r n : Nat) :
    (strict,some (sanction,r,some Batch.Answer.pass)) ∈ combined cured n stay [liftSale] ↔
      r = 8 ∧ 0 < n ∧ n ≤ 100 := by
  let d := file cured [liftSale]
  have i : (cured.point,strict) ∈ d.versions := List.mem_cons_self ..
  have valid : Common cured sanction stay := (clear_iff ..).mp rfl
  have g : Based d cured.point strict (court .seller) (.contract .lift) :=
    (basis_iff ..).mp rfl
  have o : InForce d cured strict (request cured stay n) order :=
    (trialOrder_iff ..).mp rfl
  have book : Batch.Compatible cured.order (primary sanction cured.xs) cured.cut :=
    (Batch.supported_iff ..).mp rfl
  have full : Received cured.order.lot cured.cut cured.xs cured.order.lot.units :=
    (received_iff ..).mp rfl
  have init : Initially cured sanction stay order := by
    intro e eq _
    cases eq
    exact ⟨rfl,100,rfl,by decide,Nat.le_refl _⟩
  have a : Assessed cured fine sanction := (assess_iff ..).mp rfl
  have p : Posted cured fine sanction := (postings_iff ..).mp rfl
  rw [combined, fineCured_iff d cured fine stay n strict sanction r _ order
    valid g o book rfl full init]
  simp only [i,a,p,true_and]
  change (4 + r = 12 ∧ 0 < n ∧ 0 + n ≤ 100) ↔ _
  omega



def alternativesFile := file cured
  [(.statute,.loss .exclude),(.contract,.loss (.attach .both)),
   (.statute,.measure .suspend (.capAt 0)),(.contract,.measure .suspend (.replace 100)),
   retain,liftSale] [strict,free]

theorem oneVersion :
    lossCase alternativesFile cured note harm 100 =
      [(strict,.response (some .unchanged) (some 8) (some false),none),
       (free,response 8,some .pass)] ∧
    fineCase alternativesFile cured fine stay 100 =
      [(strict,some (sanction,8,none)),(free,some (sanction,8,some .pass))] := by
  exact ⟨rfl,rfl⟩

end Dogma.Exchange.DeviationPrice.Tests
