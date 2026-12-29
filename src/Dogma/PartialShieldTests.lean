import Dogma.PartialShieldEffect
import Dogma.DefenceExcessTests



set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000
namespace Dogma.Personal.Alert.AfterPayment.PartialShield.Tests
open Arrangement Arrangement.Source Portion Fraction
open Fraction.Trials (cv actual filed ask later hist told addressed one each link evidence)
open Fraction.Over.Tests (pair again)
open Fraction.Parallel (Cash)

def d := Fraction.Trials.second
def other := Fraction.Trials.first
def twins := pair ⟨6,0⟩
def portion (p : Dossier) := {p with whole := .no}
def base : Input := ⟨cv,actual,later,filed,.claim,each,ask 59,portion twins,.collection⟩
def money (lo hi : Nat) (reason := d) : Point :=
  ⟨link,26,reason,some ⟨lo,hi⟩⟩
def twenty := money 2 22
def right := (ask 60).what
def seen58 : Over.Answer := ⟨right,⟨2,58,0⟩,⟨58,0,1⟩,some .mayRaise⟩
def proofAt (g : Point) (t : Moment := ⟨8,1⟩) (r := ask 59) : Declaration :=
  ⟨0,2,r,g,t⟩
def invoked (g : Point) (r := ask 59) : Argument := ⟨g,some (proofAt g ⟨8,1⟩ r),true⟩
def hearing : Hearing := ⟨invoked twenty,[]⟩
def decision : Decision := ⟨seen58,⟨2,58,0⟩,20,20⟩

theorem firstCase :
    previous base d = [] ∧ previous {base with p := twins} d = [(twins.cash,seen58)] ∧
    read base twenty = [(twins.cash,seen58)] ∧
    amount twenty seen58 = 20 ∧
    run base hearing = [(twins.cash,decision)] ∧
    decision.refused = 21 ∧ decision.left = 38 ∧ decision.unasked = 0 := by
  repeat' first | apply And.intro | rfl

theorem witness : Decided base hearing twins.cash decision := by
  apply (run_iff ..).mp
  rw [firstCase.2.2.2.2.1]
  exact List.Mem.head _


def askAt (t : Moment) (n := 60) := {ask n with time := t}
def stages (t : Moment) (g := twenty) :=
  let r := askAt t
  (read {base with r := r} g).map fun z =>
    (z.2.cash.openAmount,z.2.demand.credited,z.2.demand.extra,amount g z.2,z.2.plea)
def staged (t : Moment) :=
  let r := askAt t
  (run {base with r := r} ⟨invoked twenty r,[]⟩).map fun z =>
    (z.2.atRequest.cash.openAmount,z.2.paidLater,z.2.blocked,z.2.left)

theorem payments :
    stages ⟨4,9⟩ = [] ∧ stages ⟨5,0⟩ = [] ∧
    stages ⟨5,1⟩ = [(60,60,0,20,some .mayRaise)] ∧
    stages ⟨6,0⟩ = [(58,58,2,20,some .mayRaise),(59,59,1,20,some .mayRaise),
      (59,59,1,20,some .mayRaise),(60,60,0,20,some .mayRaise)] ∧
    stages ⟨6,1⟩ = [(58,58,2,20,some .mayRaise)] ∧
    stages ⟨6,1⟩ (money 0 20) = [(58,58,2,18,some .mayRaise)] ∧
    stages ⟨6,1⟩ (money 0 2) = [(58,58,2,0,none)] ∧
    staged ⟨6,0⟩ = [(58,0,20,38),(59,1,20,38),(59,1,20,38),(60,2,20,38)] := by
  repeat' first | apply And.intro | rfl

def sample (i : Input) (g : Point := twenty) :=
  (run i ⟨invoked g i.r,[]⟩).map fun z =>
    (z.2.atRequest.demand.extra,z.2.availableUnits,z.2.blocked,z.2.left,z.2.unasked)
def returns (cs : Cash) := {base with p := portion (evidence cs),r := ask 60}

theorem beforeAndAfter :
    sample (returns []) = [(0,20,20,40,0)] ∧
    sample (returns [one]) = [(1,20,20,39,0)] ∧
    sample (returns twins.cash) = [(2,20,20,38,0)] ∧
    sample base (money 0 20) = [(1,18,18,40,0)] ∧
    sample {base with r := ask 20} = [(0,20,20,0,38)] ∧
    sample {base with r := ask 20} (money 22 42) = [(0,0,0,20,38)] ∧
    sample {base with r := ask 20} (money 12 32) = [(0,10,10,10,38)] ∧
    sample {base with r := ask 19} = [(0,19,19,0,39)] ∧
    sample {base with r := ask 21} = [(0,20,20,1,37)] := by
  repeat' first | apply And.intro | rfl

def totals (i : Input) (s : Hearing := hearing) :=
  (run i s).map fun z => (z.2.availableUnits,z.2.blocked,z.2.left)
def joint (g : Point) : Hearing := ⟨invoked twenty,[invoked g]⟩
def pairAt (lo hi : Nat) := joint (money lo hi other)

theorem overlap :
    totals base (pairAt 2 22) = [(20,20,38)] ∧
    totals base (pairAt 12 32) = [(30,30,28)] ∧
    totals base (pairAt 22 42) = [(40,40,18)] ∧
    totals base (pairAt 2 60) = [(58,58,0)] ∧
    totals base ⟨invoked (money 12 32 other),[invoked twenty]⟩ = [] ∧
    totals {base with p := {base.p with issue := other}}
      ⟨invoked (money 12 32 other),[invoked twenty]⟩ = [(30,30,28)] ∧
    totals base (joint twenty) = [] ∧ totals base (joint (money 12 32)) = [] ∧
    totals base (joint {money 12 32 other with receipt := 25}) = [] ∧
    totals base (joint {money 12 32 other with ref := {link with call := 23}}) = [] := by
  repeat' first | apply And.intro | rfl

def statement (x : Declaration) (i := base) :=
  totals i ⟨⟨twenty,some x,true⟩,[]⟩
def valid := proofAt twenty
def unopposed : List (Nat × Nat × Nat) := [(20,0,58)]
def person (r : Item Bond) (n : Person) := {r with what := {r.what with debtor := n}}

theorem address :
    statement valid = [(20,20,38)] ∧
    totals base ⟨⟨twenty,none,true⟩,[]⟩ = unopposed ∧
    totals base ⟨⟨twenty,some valid,false⟩,[]⟩ = unopposed ∧
    statement {valid with sender := 1} = unopposed ∧
    statement {valid with target := 1} = unopposed ∧
    statement {valid with request := person base.r 1} = unopposed ∧
    statement {valid with request := {base.r with uid := 27}} = unopposed ∧
    statement {valid with request := ask 58} = unopposed ∧
    statement {valid with reason := money 2 22 other} = unopposed ∧
    statement {valid with reason := money 3 23} = unopposed ∧
    statement {valid with reason := {twenty with ref := {link with instrument := 99}}} = unopposed ∧
    statement {valid with received := ⟨7,0⟩} = unopposed ∧
    statement {valid with received := ⟨8,0⟩} = unopposed ∧
    statement {valid with received := ⟨8,2⟩} = unopposed ∧
    statement valid {base with h := hist ⟨8,1⟩} = unopposed ∧
    statement valid {base with h := hist ⟨8,0⟩} = [(20,20,38)] := by
  repeat' first | apply And.intro | rfl

def expires (t : Moment) :=
  {later with dates := fun j => {later.dates j with expires := some t}}
def late (arose : Moment) (d' : Defect) (k : Cut) : Input :=
  let h : History := {later with
    raw := {later.raw with issues := [d'],told := []}
    dates := fun _ => ⟨link,arose,some ⟨5,1⟩,none⟩}
  {base with h := h,p := {base.p with issue := d'},k := k}
def lateIssue : Defect := ⟨102,⟨5,1⟩⟩
def clock (a : Moment) (k : Cut) (d' := lateIssue) :=
  let i := late a d' k
  (run i ⟨invoked {twenty with d := d'},[]⟩).map fun z =>
    (z.2.atRequest.plea,z.2.availableUnits,z.2.blocked)

theorem deadlines :
    clock ⟨1,0⟩ .payment = [(some .outside,0,0)] ∧
    clock ⟨1,0⟩ .origin = [(some .mayRaise,20,20)] ∧
    clock ⟨5,0⟩ .origin = [(some .outside,0,0)] ∧
    clock ⟨5,1⟩ .collection = [(some .mayRaise,20,20)] ∧
    clock ⟨1,0⟩ .collection ⟨102,⟨8,0⟩⟩ = [(some .inactive,0,0)] ∧
    clock ⟨8,0⟩ .collection = [(some .inactive,0,0)] ∧
    read {base with h := expires ⟨8,0⟩} twenty =
      [(twins.cash,{seen58 with plea := some .inactive})] ∧
    totals {base with h := expires ⟨8,0⟩} = [(0,0,58)] ∧
    totals {base with h := expires ⟨8,1⟩} = unopposed ∧
    totals {base with h := expires ⟨8,2⟩} = [(20,20,38)] ∧
    read {base with r := askAt ⟨8,2⟩} twenty = [] := by
  repeat' first | apply And.intro | rfl

def prior (h : History) (t : Moment) :=
  (instruct cv ⟨0,0⟩ [] .yes {h with raw := {h.raw with stop := t}} filed .claim each).map
    fun b => (b.instruction.mustTell,b.instruction.notTold)
def written := addressed (told hist ⟨4,0⟩)
def summons (key := 23) (t : Moment := ⟨3,0⟩) : Input :=
  let f := {later.raw with p := {later.raw.p with suit := some (23,⟨2,1⟩)},
                            joined := [⟨25,11,t,⟨2,0,key⟩⟩]}
  {base with x := {filed with suit := some {filed.call with uid := 23,time := ⟨2,1⟩}},
             h := {later with raw := f}, w := .lawsuit}

theorem channels :
    prior later ⟨4,1⟩ = some ([],[]) ∧
    prior written ⟨4,0⟩ = some ([other,d],[other,d]) ∧
    prior written ⟨4,1⟩ = some ([other,d],[other]) ∧
    prior (addressed (hist ⟨4,1⟩)) ⟨4,1⟩ = some ([],[]) ∧
    totals {base with h := addressed later} = [(0,0,58)] ∧
    read {base with h := addressed later} twenty =
      [(twins.cash,{seen58 with plea := some .lost})] ∧
    totals {base with h := addressed later,w := .lawsuit} = [(20,20,38)] ∧
    totals {base with h := written} (pairAt 12 32) = [(20,20,38)] ∧
    totals {base with h := written,v := .byDefect .all} (pairAt 12 32) = [(0,0,58)] ∧
    totals {base with h := addressed (told hist ⟨5,0⟩)} = [(0,0,58)] ∧
    totals {base with h := addressed (told hist ⟨4,99⟩)} = [(20,20,38)] ∧
    totals summons = [(0,0,58)] ∧ totals (summons 22) = [(20,20,38)] ∧
    totals (summons 23 ⟨5,0⟩) = [(20,20,38)] := by
  repeat' first | apply And.intro | rfl

def withPair (t : Moment) (n := 1) := {base with p := portion (pair t n)}
def tied := withPair ⟨8,0⟩
def exhausted := withPair ⟨8,0⟩ 59
def closeRows (i : Input) :=
  (run i hearing).map fun z =>
    (z.1.map Item.uid,z.2.atRequest.demand.credited,z.2.atRequest.demand.extra,
     z.2.availableUnits,z.2.paidLater,z.2.blocked,z.2.left,z.2.finalCash.extra)

theorem oneOrder :
    closeRows tied = [([27,29],58,1,20,0,20,38,0),([27],59,0,20,1,20,38,0)] ∧
    closeRows exhausted = [([27,29],0,59,0,0,0,0,0),([27],59,0,20,59,0,0,0)] ∧
    closeRows (withPair ⟨7,9⟩ 60) = [([27,29],0,59,0,0,0,0,1)] ∧
    closeRows (withPair ⟨8,1⟩ 6) = [([27],59,0,20,6,15,38,0)] ∧
    closeRows (withPair ⟨8,2⟩ 6) = [([27],59,0,20,0,20,39,0)] ∧
    closeRows {base with p := portion (evidence [{one with time := ⟨8,0⟩},again ⟨8,0⟩])} =
      [([27,29],58,1,20,0,20,38,0),([27],59,0,20,1,20,38,0),
       ([29],59,0,20,1,20,38,0),([],59,0,20,2,20,37,0)] := by
  repeat' first | apply And.intro | rfl



theorem hybrid :
    (∃ u, ([one],u) ∈ read exhausted twenty ∧ u.plea = some .mayRaise) ∧
    (∃ u, (exhausted.p.cash,u) ∈ read exhausted twenty ∧ u.plea = none) ∧
    ¬ (∀ es u, (es,u) ∈ read exhausted twenty → u.plea = some .mayRaise) ∧
    ¬ ∃ es y, (es,y) ∈ run exhausted hearing ∧ y.atRequest.demand.credited = 59 ∧
      y.blocked = 20 := by
  let u : Over.Answer := ⟨right,⟨1,59,0⟩,⟨59,0,0⟩,some .mayRaise⟩
  let v : Over.Answer := ⟨right,⟨60,0,0⟩,⟨0,0,59⟩,none⟩
  have eq : read exhausted twenty = [(exhausted.p.cash,v),([one],u)] := rfl
  rw [eq]
  refine ⟨⟨u,by simp,rfl⟩,⟨v,by simp,rfl⟩,fun all => ?_,?_⟩
  · have e := all _ v (List.Mem.head _)
    contradiction
  rintro ⟨es,y,m,k,b⟩
  have p : (es.map Item.uid,y.atRequest.demand.credited,y.atRequest.demand.extra,
      y.availableUnits,y.paidLater,y.blocked,y.left,y.finalCash.extra) ∈ closeRows exhausted :=
    List.mem_map.mpr ⟨(es,y),m,rfl⟩
  rw [oneOrder.2.1,k,b] at p
  simp at p

def wrong (t : Moment) : Item Delivery :=
  {again t with what := {one.what with recipient := 1}}
def bad (e : Item Delivery) := {base with p := portion (evidence [one,e])}

theorem attempt :
    read base (money 4 4) = [] ∧ read base (money 5 4) = [] ∧
    read base (money 0 60) = [] ∧ read base (money 41 61) = [] ∧
    read base (whole base d) = [] ∧
    read {base with p := twins} twenty = [] ∧
    read {base with p := {base.p with whole := .unknown}} twenty = [] ∧
    read {base with p := {base.p with complete := .unknown}} twenty = [] ∧
    read {base with p := {base.p with ref := {link with call := 23}}} twenty = [] ∧
    read {base with p := {base.p with issue := other}} twenty = [] ∧
    read base {twenty with receipt := 27} = [] ∧
    read base {twenty with d := ⟨102,⟨1,3⟩⟩} = [] ∧
    read {base with r := person base.r 1} twenty = [] ∧
    read {base with r := {base.r with what := {right with creditor := 1}}} twenty = [] ∧
    read {base with r := ask 0} twenty = [] ∧
    read {base with x := {filed with call := {filed.call with uid := 23}}} twenty = [] ∧
    read {base with a := {actual with payable := .unknown}} twenty = [] ∧
    read {base with a := {actual with actual := {actual.actual with time := ⟨5,1⟩}}} twenty = [] ∧
    read {base with h := {later with raw := {later.raw with agreement := true}}} twenty = [] ∧
    read (bad (wrong ⟨8,0⟩)) twenty = [] ∧
    read (bad {again ⟨8,0⟩ with uid := 27}) twenty = [] ∧
    read (bad {again ⟨8,0⟩ with uid := 28}) twenty = [] ∧
    read (bad (again ⟨5,0⟩)) twenty = [] ∧
    read (bad (wrong ⟨8,1⟩)) twenty = read (bad (again ⟨8,1⟩)) twenty ∧
    run (bad (wrong ⟨8,1⟩)) hearing = [] ∧
    run (bad (wrong ⟨8,2⟩)) hearing = run (bad (again ⟨8,2⟩)) hearing := by
  repeat' first | apply And.intro | rfl



def tiny := {tied with r := ask 1}
def different : Hearing :=
  ⟨invoked (money 1 2) tiny.r,[invoked (money 2 3 other) tiny.r]⟩
theorem differentOrders :
    (run tiny different).map (fun e =>
      (e.1.map Item.uid,e.2.atRequest.plea,e.2.availableUnits,e.2.paidLater,e.2.blocked)) =
    [([27,29],none,1,0,1),([27],some .mayRaise,1,1,0)] ∧
    (∀ es y, (es,y) ∈ run tiny different → y.availableUnits ≤ 1) := by
  refine ⟨rfl,fun es y m => ?_⟩
  have adm := (answer_iff ..).mpr ((run_iff ..).mp m).1
  have req := (accounts adm).2.2.2.2.1
  have bd := (limits m).2.1
  change _ + _ = 1 at req
  exact Nat.le_trans bd (Nat.le.intro req)

theorem exactly (n k : Nat) : Split base hearing twins.cash n k ↔ n = 21 ∧ k = 38 := by
  rw [← split_iff,firstCase.2.2.2.2.1]
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,true_and,
    exists_eq_left]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩

end Dogma.Personal.Alert.AfterPayment.PartialShield.Tests
