import Dogma.SurvivalCutProtection
import Dogma.LateAfterTests

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
namespace Dogma.Accepted.SurvivalCut.Tests
open SurvivingLoss Redress
open Obligations.Penalty (Tariff Selected)

def atDay (d : Nat) (n := 0) : Moment := ⟨d,n⟩
def cut := atDay 7
def schedule (due goods decision : Moment) : File :=
  {delayed with order := {delayed.order with due := due}
                goods := {delayed.goods with act := {delayed.goods.act with time := goods}}
                decision := {delayed.decision with time := decision}}
def sale := schedule (atDay 2) (atDay 3) (atDay 5)
def loss7 : Loss := ⟨31,3,6,20,10,atDay 2 1,true,1,7⟩
def dataAt (f : File) (x : Loss) (v := Evidence.yes) (shown := cut) : Request :=
  ⟨f,{After.Tests.evidence v with breach := incident f},⟨incident f,After.period f,x,shown⟩⟩
def q := dataAt sale loss7
def funds (k := 31) (coin := 1) : Terms := ⟨fun _ => ⟨k,coin⟩,none⟩
def m := funds 31
def paid : Wire := ⟨90,3,atDay 2 2,⟨.damages,6,10,20,7,7⟩⟩
def move (time : Moment) := {paid with time := time}
def amount (n : Nat) := {paid with what := {paid.what with paid := n}}
def latePay := move (atDay 3 1)
def claim : Bond := ⟨31,3,6,.derived 6,10,20,.doAct,.money 1,7⟩
def book (n left extra : Nat) (release := 0) : Position :=
  ⟨⟨n,left + release,extra⟩,release,left⟩
def due (n left : Nat) (extra := 0) (release := 0) : Option Answer :=
  some (.ended,.culpable,some (claim,some (book n left extra release)))
def run (es : List Wire) (terms := m) := review (q.withRows es) cut terms
def raw (es : List Wire) :=
  Redress.demand q.fault.breach cut loss7 true (es.map (transfer m))



theorem beforeGoods :
    raw [paid] = some 0 ∧
    evaluate (q.withRows [paid]) cut m = due 0 7 ∧
    evaluate (q.withRows [latePay]) cut m = due 7 0 ∧
    run [] = due 0 7 ∧ run [paid] = due 7 0 ∧ run [latePay] = due 7 0 ∧
    run [move (atDay 6)] = due 7 0 ∧
    current claim (book 7 0 0) = none := by
  repeat' first | apply And.intro | rfl


theorem changeOne :
    raw [amount 6] = some 1 ∧ run [amount 6] = due 6 1 ∧
    current claim (book 6 1 0) = some {claim with units := 1} ∧
    evaluate (q.withRows [amount 6]) cut m = due 0 7 := by
  repeat' first | apply And.intro | rfl

theorem witness :
    Scope (q.withRows [paid]) cut ∧ Title (q.withRows [paid]) cut .culpable claim ∧
    Verified (q.withRows [paid]) cut m claim ∧
    Statement (q.withRows [paid]) cut m claim (book 7 0 0) :=
  ((review_iff (q.withRows [paid]) cut m .ended .culpable claim (book 7 0 0)).mp
    beforeGoods.2.2.2.2.1).2

theorem settleEarly :
    raw [paid] = some 0 ∧ current claim (book 7 0 0) = none ∧
    claim.direct sale.goods.act = false ∧ volume sale.order.claim cut [transfer m paid] = 0 := by
  have h := (review_iff (q.withRows [paid]) cut m .ended .culpable claim (book 7 0 0)).mpr
    ⟨rfl,witness⟩
  refine ⟨rawDemand h ?_,(closed_iff h).mpr (.inl (Nat.le_refl _)),
    separateGoods h (k := 12) rfl⟩
  intro e he _ _ _
  change e ∈ [paid] at he
  have eq : e = paid := by simpa using he
  subst e
  rfl


def pos (n : Nat) := atDay 5 n
def localCase := dataAt (schedule (pos 2) (pos 6) (pos 8)) {loss7 with atTime := pos 3} .yes (pos 8)
def localReview (es : List Wire) := review (localCase.withRows es) (pos 10) m
theorem pinned :
    localReview [] = due 0 7 ∧ localReview [move (pos 4)] = due 7 0 ∧
    localReview [{amount 6 with time := pos 4}] = due 6 1 ∧
    localReview [move (pos 7)] = due 7 0 ∧ localReview [move (pos 9)] = due 7 0 := by
  repeat' first | apply And.intro | rfl



def fee := {paid with what := {paid.what with name := .penalty}}
def foreignDebt := {paid with what := {paid.what with debt := 52}}
def wrongFace := {paid with what := {paid.what with fullAmount := 11}}
def disputed7 : Option Answer := some (.ended,.culpable,some (claim,none))
theorem attack :
    raw [fee] = some 0 ∧ run [fee] = due 0 7 ∧
    raw [foreignDebt] = some 0 ∧ run [foreignDebt] = due 0 7 ∧
    run [paid] (funds 32) = due 0 7 ∧ run [paid] (funds 31 2) = due 0 7 ∧
    run [{paid with deal := 99}] = due 0 7 ∧
    run [{paid with what := {paid.what with recipient := 9}}] = due 0 7 ∧
    run [{paid with what := {paid.what with payer := 9}}] = due 0 7 ∧
    run [wrongFace] = disputed7 ∧ run [amount 0] = due 0 7 ∧
    run [amount 10] = due 7 0 3 ∧ run [paid,latePay] = none ∧
    run [latePay,{paid with uid := 92}] = none ∧ run [paid,{paid with uid := 92}] = none := by
  repeat' first | apply And.intro | rfl

theorem timeEdges :
    run [move (atDay 2)] = due 0 7 ∧ raw [move (atDay 2)] = some 7 ∧
    run [move loss7.atTime] = due 0 7 ∧ raw [move loss7.atTime] = some 0 ∧
    run [move sale.goods.act.time] = none ∧ run [move sale.decision.time] = none ∧
    run [move cut] = due 7 0 ∧ run [move (atDay 7 1)] = due 0 7 ∧
    review (q.withRows [paid]) (atDay 6) m = some (.ended,.culpable,none) ∧
    review (q.withRows [paid]) (atDay 4) m = none := by
  repeat' first | apply And.intro | rfl

def pact : Item Agreement := ⟨79,3,atDay 2 3,⟨6,31,10,20⟩⟩
def stop := {m with stop := some pact}


theorem crossingStop :
    run [paid] stop = due 7 0 ∧ run [latePay] stop = due 0 0 0 7 ∧
    run [amount 3] stop = due 3 0 0 4 ∧
    Redress.demand q.fault.breach cut loss7 true (tape (q.withRows [amount 3]) cut stop) = some 4 ∧
    run [move pact.time] stop = disputed7 ∧
    run [latePay] {stop with stop := some {pact with deal := 99}} = due 7 0 := by
  repeat' first | apply And.intro | rfl



def fixed : Tariff := ⟨4,0,none⟩
def periodic : Tariff := ⟨0,100,none⟩
def offer : Forfeit.Writing.Offer :=
  ⟨⟨10,true⟩,⟨20,true⟩,[(sale.order.claim,.delay)],.signed,.signed,true,fixed,true⟩
def clause : Papers := ⟨none,some offer,.established,atDay 1,none,1⟩
def law : Papers :=
  ⟨some ⟨sale.order.claim,.delay,periodic,.unknown⟩,none,.established,atDay 1,none,1⟩
def remedy (d : Papers) (v := Evidence.yes) (k := Forfeit.Law.File.Source.Basis.agreement) :=
  inspect sale cut (dataAt sale loss7 v).fault m d k none
def noCause := dataAt sale {loss7 with linked := false}
def noValue := dataAt sale {loss7 with units := 0}

theorem otherProtection :
    remedy clause = ⟨some (.ended,incident sale),some .culpable,some ⟨.contract,fixed⟩,none⟩ ∧
    remedy law .yes .law = ⟨some (.ended,incident sale),some .culpable,
      some ⟨.statute,periodic⟩,none⟩ ∧
    report noCause cut m clause .agreement =
      ⟨some (.ended,incident sale),some .culpable,some ⟨.contract,fixed⟩,
        some (.ended,.culpable,none)⟩ ∧
    report noValue cut m law .law =
      ⟨some (.ended,incident sale),some .culpable,some ⟨.statute,periodic⟩,
        some (.ended,.culpable,none)⟩ ∧
    report (q.withRows [paid]) cut m clause .agreement =
      ⟨some (.ended,incident sale),some .culpable,some ⟨.contract,fixed⟩,due 7 0⟩ := by
  repeat' first | apply And.intro | rfl

theorem missingConditions :
    remedy clause .unknown = ⟨some (.ended,incident sale),some .pending,none,none⟩ ∧
    remedy clause .no = ⟨some (.ended,incident sale),some .lawful,none,none⟩ ∧
    remedy clause .conflict = ⟨some (.ended,incident sale),some .inconsistent,none,none⟩ ∧
    (remedy {clause with draft := none}).tariff = none ∧
    (remedy {clause with draft := some {offer with form := .oral}}).tariff = none ∧
    (remedy {clause with proof := .openForm}).tariff = none ∧
    (remedy {clause with active := atDay 3}).tariff = none ∧
    (remedy {clause with untilDay := atDay 2}).tariff = none ∧
    (remedy {clause with draft := some {offer with subject := [(sale.order.claim,.quality)]}}).tariff
      = none ∧
    (remedy {clause with draft := some {offer with creditor := ⟨29,true⟩}}).tariff = none ∧
    (remedy law).tariff = none ∧ (remedy clause .yes .law).tariff = none := by
  repeat' first | apply And.intro | rfl

def wrong := {q.fault with breach := {q.fault.breach with event := atDay 1}}
def onTime := schedule (atDay 3) (atDay 3) (atDay 5)
def refused := {sale with decision := {sale.decision with what :=
  {sale.decision.what with finalReceipt := .no}}}
def cashContext : Dogma.Interest.Relation :=
  ⟨sale.order.claim,.commercialCompany,.commercialCompany,.price,.silent,.includeFee⟩

theorem guards :
    connection onTime cut = none ∧ connection refused cut = none ∧
    connection {sale with faulty := true} cut = none ∧
    connection {sale with otherGround := true} cut = none ∧
    answers .quotation sale cut = [⟨.noConclusion,true,false,false,true⟩] ∧
    answers .acceptance sale cut = [⟨.ended,true,false,false,true⟩] ∧
    answers .acceptance {refused with awards := [paid]} cut =
      [⟨.remains,true,false,false,false⟩] ∧
    inspect sale cut wrong m clause .agreement (some q.record) =
      ⟨some (.ended,incident sale),none,none,none⟩ ∧
    ForcedUse.Interests.report .separate (After.calendar sale) cashContext 0 (atDay 2 1) true
      = none := by
  repeat' first | apply And.intro | rfl

def mid := {amount 2 with uid := 91,time := atDay 3 2}
def moved3 := {amount 3 with time := atDay 6}

theorem withOthers :
    run [mid] = due 2 5 ∧ run [amount 3,mid] = due 5 2 ∧ run [mid,moved3] = due 5 2 ∧
    run [paid,mid] = due 7 0 2 ∧ run [mid,move (atDay 6)] = due 7 0 2 ∧
    raw [amount 3,mid] = some 2 ∧ raw [mid,moved3] = some 2 := by
  repeat' first | apply And.intro | rfl

theorem validLeft : Valid q cut m ([] ++ amount 3 :: [mid]) :=
  ⟨(entered_iff ..).mp rfl,(clean_iff ..).mp rfl⟩
theorem validRight : Valid q cut m ([mid] ++ moved3 :: []) :=
  ⟨(entered_iff ..).mp rfl,(clean_iff ..).mp rfl⟩

theorem realMove :
    report (q.withRows [amount 3,mid]) cut m clause .agreement =
      report (q.withRows [mid,moved3]) cut m clause .agreement :=
  fullAcross (xs := []) (ys := [mid]) (us := [mid]) (vs := []) (u := atDay 6)
    (e := amount 3) clause .agreement rfl validLeft validRight rfl rfl rfl rfl
    (fun _ h => by cases h.1)

theorem realInsert :
    ∃ r, run [amount 3,mid] = some (.ended,.culpable,some (claim,some r)) ∧
      r.outstanding = 2 ∧ r.cash.credited = 5 ∧ r.cash.extra = 0 ∧ current claim r ≠ none := by
  obtain ⟨r,a,b,c,d,g⟩ := reduced (xs := []) (ys := [mid]) (e := amount 3)
    (p := book 2 5 0) (b := claim) (v := .culpable) (s := .ended) validLeft
    ((pays_iff ..).mp rfl) rfl (by rintro ⟨w,h⟩; cases h.1) withOthers.1
  exact ⟨r,a,b,c,d,fun n => (by decide : ¬ 5 ≤ 3) (g.mp n)⟩

def second := dataAt sale {loss7 with id := 32}
def claim32 := {claim with key := 32}
theorem assignOnce :
    run [paid] m = due 7 0 ∧
    review (second.withRows [paid]) cut m = some (.ended,.culpable,some (claim32,some (book 0 7 0))) ∧
    run [paid] (funds 32) = due 0 7 ∧
    review (second.withRows [paid]) cut (funds 32) =
      some (.ended,.culpable,some (claim32,some (book 7 0 0))) := by
  repeat' first | apply And.intro | rfl

def asOf (u : Moment) := Redress.demand q.fault.breach u loss7 true [transfer m paid]

theorem retrospective :
    asOf loss7.atTime = some 7 ∧ asOf paid.time = some 0 ∧
    asOf sale.goods.act.time = some 0 ∧ asOf sale.decision.time = some 0 ∧
    asOf cut = some 0 ∧ connection sale paid.time = none := by
  have h := (review_iff (q.withRows [paid]) cut m .ended .culpable claim (book 7 0 0)).mpr
    ⟨rfl,witness⟩
  have timeline := oneCut (e := paid) h rfl ((pays_iff ..).mp rfl)
    (by rintro ⟨_,j⟩; cases j.1)
  exact ⟨timeline loss7.atTime rfl,timeline paid.time rfl,timeline sale.goods.act.time rfl,
    timeline sale.decision.time rfl,timeline cut rfl,rfl⟩



theorem combined :
    Redress.demand q.fault.breach cut loss7 true [transfer m paid,sale.goods.act] = some 0 ∧
    Redress.demand q.fault.breach cut loss7 true [sale.goods.act,transfer m latePay] = some 0 ∧
    Redress.demand q.fault.breach cut loss7 true [transfer m latePay,sale.goods.act] = none ∧
    Redress.demand q.fault.breach cut loss7 true [sale.goods.act] = some 7 := by
  repeat' first | apply And.intro | rfl

theorem sourceOnly :
    (remedy law .yes .law).tariff = some ⟨.statute,periodic⟩ ∧
    Forfeit.Law.File.menu (page sale cut q.fault law) = [] := ⟨rfl,rfl⟩

end Dogma.Accepted.SurvivalCut.Tests
