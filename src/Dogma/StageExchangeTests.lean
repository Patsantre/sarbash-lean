import Dogma.StageExchangeRights

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Dogma.Exchange.Batch.StageExchange.Tests
open StagePrices (Act Piece Tape gross)
open ServiceStage (Dates View)
open TierPrice (Table)



def day (n : Nat) : Moment := ⟨n,0⟩
def seven := day 7
def termsFor (k : Nat) : List Instalments.Piece := [⟨.terms,k,none,none⟩]
def serviceBond : Bond := ⟨81,505,55,.agreement,13,29,.doAct,.service 44,3⟩
def work (n : Nat) : Bond := ⟨82,505,55,.agreement,29,13,.doAct,.work 99,n⟩
def contract : Table :=
  ⟨{supply := ⟨serviceBond,true,false,false,termsFor 81⟩,
    cash := work 5, divisiblePrice := true, conversion := .unknown,
    sequence := .calendar, due := day 4},[2,1,2]⟩
def dates (_ : Nat) : Dates := ⟨day 3,day 4⟩
def file (xs : Tape) : Input := ⟨⟨contract,termsFor 82,xs,dates⟩,true⟩
def operations (is : List Nat) : Piece := ⟨⟨81,13,29,.service 44,is.length⟩,is⟩
def done (n : Nat) : Piece := ⟨⟨82,29,13,.work 99,n⟩,[]⟩
def event (d : Nat) (a : Act) : Item Act := ⟨700+d,505,day d,a⟩
def take (d : Nat) (p : Piece) := event d (.accepted p)
def barter (i : Nat) := file [take 1 (operations [i])]
def one : View := ⟨⟨1,0⟩,[⟨1,2,dates 1⟩],[⟨2,1,dates 2⟩,⟨3,2,dates 3⟩]⟩
def two : View := ⟨⟨1,0⟩,[⟨2,1,dates 2⟩],[⟨1,2,dates 1⟩,⟨3,2,dates 3⟩]⟩

theorem histories : Facts (barter 1) seven one ∧ Facts (barter 2) seven two :=
  ⟨(read_iff ..).mp rfl,(read_iff ..).mp rfl⟩

def flat (i : Nat) := Package.read contract.book (gross (barter i).xs) seven

theorem oldCase (r : Remedy) :
    ServiceStage.read (barter 1).toFile seven = none ∧
    ServiceStage.read (barter 2).toFile seven = none ∧
    ServiceStage.choose (barter 1).toFile seven .buyer .author r 3 = none ∧
    ServiceStage.choose (barter 2).toFile seven .buyer .author r 4 = none ∧
    flat 1 = some ⟨1,0⟩ ∧ flat 2 = some ⟨1,0⟩ ∧
    (Package.sums contract.book ⟨1,0⟩).acceptedPrice = ⟨5,3⟩ := by
  repeat' first | apply And.intro | rfl

def summary (f : Input) (t := seven) :=
  (evaluate f t .author).map fun o =>
    (o.rows.z.taken,o.rows.z.paid,o.equivalent,o.outstanding,o.forAccepted,o.dueNow,
      o.suspend,o.abandon)

theorem differentGoods :
    summary (barter 1) =
      some (1,0,2,5,some (work 2),some (work 2),some (.fixed 3),some (.fixed 3)) ∧
    summary (barter 2) =
      some (1,0,1,5,some (work 1),some (work 1),some (.fixed 4),some (.fixed 4)) ∧
    summary (file [take 1 (operations [1,3])]) =
      some (2,0,4,5,some (work 4),some (work 4),some (.fixed 1),some (.fixed 1)) ∧
    summary (file [take 1 (operations [1]),take 2 (operations [2])]) =
      some (2,0,3,5,some (work 3),some (work 3),some (.fixed 2),some (.fixed 2)) := by
  repeat' first | apply And.intro | rfl



theorem changeNumber (r : Remedy) (n : Nat) :
    (choose (barter 1) seven 29 .author r n = some .allowed ↔ 0 < n ∧ n ≤ 3) ∧
    (choose (barter 2) seven 29 .author r n = some .allowed ↔ 0 < n ∧ n ≤ 4) := by
  have a : ServiceStage.ShortSupply contract one seven :=
    ⟨rfl,by decide,by decide,⟨_,List.Mem.head _,rfl⟩⟩
  have b : ServiceStage.ShortSupply contract two seven :=
    ⟨rfl,by decide,by decide,⟨_,List.Mem.head _,rfl⟩⟩
  rw [author_iff histories.1 _ _ _ (by cases r <;> rfl),
      author_iff histories.2 _ _ _ (by cases r <;> rfl)]
  exact ⟨and_iff_right rfl |>.trans (and_iff_right a),
         and_iff_right rfl |>.trans (and_iff_right b)⟩

theorem boundary (r : Remedy) :
    choose (barter 1) seven 29 .author r 3 = some .allowed ∧
    choose (barter 1) seven 29 .author r 4 = some .excluded ∧
    choose (barter 2) seven 29 .author r 4 = some .allowed ∧
    choose (barter 2) seven 29 .author r 5 = some .excluded ∧
    choose (barter 2) seven 29 .author r 0 = some .excluded ∧
    choose (barter 2) seven 13 .author r 4 = none := by
  cases r <;> repeat' first | apply And.intro | rfl



theorem noVolumeRule (r : Remedy) :
    ¬ ∃ test : Totals → Prop, ∀ f w, Facts f seven w →
      (test w.z ↔ choose f seven 29 .author r 4 = some .allowed) := by
  rintro ⟨test,rule⟩
  have yes : test two.z := (rule _ _ histories.2).mpr ((changeNumber r 4).2.mpr (by decide))
  have no := (changeNumber r 4).1.mp ((rule _ _ histories.1).mp yes)
  omega

def perform (n : Nat) := file [take 1 (operations [1]),take 2 (done n)]
def showOnly := file [take 1 (operations [1]),event 2 (.handed (done 4))]
def back := file [take 1 (operations [1]),take 2 (done 4),event 8 (.returned 702)]
def firstAndLast :=
  file [take 1 (operations [1]),take 2 (operations [3]),event 8 (.returned 701)]



theorem actualWork (r : Remedy) :
    summary showOnly = summary (barter 1) ∧
    summary (perform 1) =
      some (1,1,2,4,some (work 1),some (work 1),some (.fixed 3),some (.fixed 3)) ∧
    summary (perform 4) =
      some (1,4,2,1,none,none,some (.fixed 1),some (.fixed 1)) ∧
    choose showOnly seven 29 .author r 2 = some .allowed ∧
    choose (perform 4) seven 29 .author r 1 = some .allowed ∧
    choose (perform 4) seven 29 .author r 2 = some .excluded ∧
    choose (perform 5) seven 29 .author r 1 = some .excluded ∧
    read (perform 6) seven = none ∧
    summary back = summary (perform 4) ∧ summary back (day 8) = summary (barter 1) ∧
    summary firstAndLast (day 8) = summary (barter 3) := by
  cases r <;> repeat' first | apply And.intro | rfl

theorem observed :
    Received serviceBond seven (gross (perform 4).xs) 1 ∧
    Received (work 5) seven (gross (perform 4).xs) 4 := by
  let w : View := {one with z := ⟨1,4⟩}
  have h : Facts (perform 4) seven w := (read_iff ..).mp rfl
  apply transfers h
  change NoReturns [take 1 (operations [1]),take 2 (done 4)]
  simp [NoReturns,take,event]

theorem alternatives :
    project (perform 1) seven 29 .author .suspend 3 = some ⟨1,3,0⟩ ∧
    project (perform 1) seven 29 .author .abandon 3 = some ⟨1,0,3⟩ ∧
    project (perform 1) seven 29 .author .abandon 4 = none ∧
    choose (barter 1) seven 29 .narrow .suspend 4 = some .unresolved ∧
    project (barter 1) seven 29 .narrow .suspend 4 = none ∧
    choose (barter 1) seven 29 .narrow .abandon 4 = some .excluded ∧
    choose (barter 2) seven 29 .narrow .abandon 4 = some .allowed ∧
    choose (barter 1) seven 29 .plusFull .suspend 5 = some .allowed ∧
    choose (barter 1) seven 29 .plusFull .abandon 5 = some .excluded := by
  repeat' first | apply And.intro | rfl

def changeRules (l : Rules) : Input :=
  {barter 1 with a := {contract with base := {contract.base with rules := l}}}

theorem exceptions :
    let f := changeRules {suspend := {mandatory := some 1},abandon := {agreed := some 2}}
    choose f seven 29 .author .suspend 2 = some .excluded ∧
    choose f seven 29 .author .abandon 2 = some .allowed ∧
    choose f seven 29 .author .abandon 3 = some .excluded ∧
    choose f seven 29 .narrow .suspend 1 = some .unresolved ∧
    choose f seven 29 .narrow .suspend 2 = some .excluded := by
  repeat' first | apply And.intro | rfl


def later : Input := {barter 1 with dates := fun i =>
  if i = 2 then ⟨day 7,day 4⟩ else dates i}
def complete := file [take 1 (operations [1]),take 8 (operations [2,3])]
def proposal := file [event 1 (.handed (operations [1]))]

theorem clocks (r : Remedy) :
    summary (barter 1) (day 4) =
      some (1,0,2,5,some (work 2),none,some (.fixed 0),some (.fixed 0)) ∧
    choose later seven 29 .author r 2 = some .allowed ∧
    choose later seven 29 .author r 3 = some .excluded ∧
    choose later ⟨7,1⟩ 29 .author r 3 = some .allowed ∧
    choose complete seven 29 .author r 3 = some .allowed ∧
    choose complete (day 8) 29 .author r 1 = some .excluded ∧
    (read proposal seven).map (due proposal) = some none ∧
    choose proposal seven 29 .author r 1 = none := by
  cases r <;> repeat' first | apply And.intro | rfl

def replacePrices (f : Input) (xs : List Nat) : Input :=
  {f with a := {f.a with prices := xs}}



theorem attackScale (r : Remedy) :
    let f := replacePrices (perform 1) [4,2,4]
    read f seven = none ∧
    ((toWork f 2).bind (fun g => summary g)) =
      some (1,1,2,4,some (work 1),some (work 1),some (.fixed 3),some (.fixed 3)) ∧
    ((toWork f 2).bind (fun g => choose g seven 29 .author r 3)) = some .allowed ∧
    ((toWork f 2).bind (fun g => choose g seven 29 .author r 4)) = some .excluded ∧
    toWork f 0 = none ∧ toWork (replacePrices (perform 1) [3,3,4]) 2 = none := by
  cases r <;> repeat' first | apply And.intro | rfl

def withoutTerms (voluntary : List Key) : Input :=
  {complete with a := {contract with base := {contract.base with
    supply := {contract.base.supply with provisions := []},voluntaryPieces := voluntary}}}

def changedWork (d : Delivery) := file [take 1 (operations [1]),take 2 ⟨d,[]⟩]

theorem attackLedger :
    read (file [take 1 (operations [1,1])]) seven = none ∧
    read (file [take 1 (operations [1]),take 3 (operations [1])]) seven = none ∧
    read (file [take 1 (operations [4])]) seven = none ∧
    read (file [take 1 {operations [1] with ids := [1,3]}]) seven = none ∧
    read (file [take 1 (operations [1]),event 2 (.returned 999)]) seven = none ∧
    read (changedWork {(done 1).delivery with recipient := 29}) seven = none ∧
    read (changedWork {(done 1).delivery with object := .money 7}) seven = none ∧
    read (changedWork {(done 1).delivery with object := .work 98}) seven = none ∧
    read (changedWork {(done 1).delivery with forKey := 81}) seven = none ∧
    read (file [take 1 (operations [1]),{take 2 (done 1) with uid := 701}]) seven = none := by
  repeat' first | apply And.intro | rfl

theorem gates :
    read {barter 1 with interlocked := false} seven = none ∧
    read {barter 1 with a := {contract with base :=
      {contract.base with divisiblePrice := false}}} seven = none ∧
    read {barter 1 with a := {contract with base :=
      {contract.base with supply := {contract.base.supply with separable := false}}}} seven = none ∧
    read (withoutTerms []) seven = none ∧
    read (withoutTerms [701]) seven = some one ∧
    (read (withoutTerms [701]) (day 8)).map ServiceStage.value = some 5 ∧
    read {perform 1 with ps := []} seven = none ∧
    read (replacePrices (barter 1) [2,0,3]) seven = none ∧
    read (replacePrices (barter 1) [2,3]) seven = none ∧
    read (replacePrices (barter 1) [2,1,1]) seven = none := by
  repeat' first | apply And.intro | rfl



def several := file [take 1 (operations [3]),take 2 (operations [1]),take 3 (done 1)]

theorem byNumber (r : Remedy) :
    operation several seven 1 29 r 1 = some (some (work 1),some .allowed) ∧
    operation several seven 2 29 r 1 = some (none,some .allowed) ∧
    operation several seven 3 29 r 1 = some (some (work 2),some .allowed) ∧
    operation several seven 3 29 r 2 = some (some (work 2),some .excluded) ∧
    operation firstAndLast (day 8) 1 29 r 3 = some (none,some .allowed) ∧
    operation firstAndLast (day 8) 3 29 r 3 = some (some (work 2),some .allowed) := by
  cases r <;> repeat' first | apply And.intro | rfl


theorem witness (r : Remedy) :
    ∃ w, Facts several seven w ∧ ServiceStage.ShortSupply several.a w seven ∧
      (∃ m, ServiceStage.Charged (fun row => row.number = 3 ∧ row.dates.money.earlier seven = true)
        w.kept w.z.paid m ∧ PartOf several.work m (some (work 2))) ∧
      ∃ k, ServiceStage.Charged (fun row => row.dates.money.earlier seven = true ∧
        row.dates.supply.earlier seven = true) w.rest (w.z.paid - ServiceStage.value w) k ∧ 1 ≤ k := by
  obtain ⟨w,h,_,a,x,_,m⟩ :=
    (operation_iff several seven 3 29 r 1 (some (work 2)) (by cases r <;> rfl)).mp
      (byNumber r).2.2.1
  exact ⟨w,h,a,x,m⟩

end Dogma.Exchange.Batch.StageExchange.Tests
