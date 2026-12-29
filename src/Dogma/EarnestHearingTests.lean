import Dogma.EarnestHearing
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Earnest.Hearing
def a : Voice := ⟨7,1,⟨1,1⟩,true⟩
def b : Voice := ⟨7,2,⟨1,1⟩,true⟩
def word (v : Intent) (p : Proof) : Evidence :=
  ⟨some (exhibit 1 v .agreedText),some (exhibit 2 .earnest p)⟩
def paidAt : Moment := ⟨1,1⟩
def now : Moment := ⟨2,1⟩
def seller (k := Intent.unknown) (p := Proof.witnesses) : File :=
  ⟨sale,transfer 10,word k p,2,[a,b]⟩
def result (x : File) (v := Use.usual) (d := now) :=
  find v x paidAt d
def loss (x : File) (v := Use.usual) :=
  cost v x paidAt now (.broken (some .taker)) 15

theorem speech :
    written sale now (word .unknown .witnesses)=true ∧
    earnestWriting sale now (word .unknown .witnesses)=false ∧
    assess .presumptive (word .unknown .witnesses)=.advance ∧
    assess .barrier (word .unknown .other)=.advance ∧
    assess .presumptive (word .unknown .other)=.earnest ∧
    assess .barrier (word .unknown .agreedText)=.earnest ∧
    defaultParts .refundOnly sale (transfer 10) paidAt now (word .unknown .witnesses)
      .taker none 15=none ∧
    result (seller .unknown)=some .advance ∧ loss (seller .unknown)=none ∧
    result (seller .unknown) .special=some .earnest ∧
    result (seller .advance) .special=none ∧
    result (seller .advance)=some .advance ∧
    result (seller .earnest)=some .earnest ∧
    loss (seller .unknown) .special=some (.taker,⟨10,0,10⟩,5) ∧
    loss (seller .unknown .other)=some (.taker,⟨10,0,10⟩,5) ∧
    loss (seller .earnest)=some (.taker,⟨10,0,10⟩,5) := by
  repeat' first | apply And.intro | rfl

def letter := seller .unknown .other
theorem joint :
    result letter=some .earnest ∧
    result letter .usual ⟨2,0⟩=some .advance ∧
    result {letter with voices:=[a]}=some .advance ∧
    result {letter with voices:=[a,{b with contract:=8}]}=some .advance ∧
    result {letter with voices:=[a,{b with whenKnown:=⟨2,2⟩}]}=some .advance ∧
    result {letter with voices:=[a,{b with freely:=false}]}=none ∧
    result {letter with invokes:=1}=some .earnest ∧
    result {letter with invokes:=10}=none ∧
    result {letter with payment:={transfer 10 with recipient:=3}}=some .notPaid ∧
    result {letter with material:=⟨none,some {exhibit 2 .earnest .other with contract:=9}⟩}=some .advance ∧
    result {letter with payment:=transfer 110}=some .outsidePrice ∧
    result letter .usual ⟨1,0⟩=none ∧
    result {letter with material:=word .advance .other}=none ∧
    cost .usual letter paidAt now .delay 15=none := by
  repeat' first | apply And.intro | rfl

def two (x y : Intent) :=
  {letter with material:=⟨some (exhibit 1 x .agreedText),some (exhibit 1 y .agreedText)⟩}

theorem twoWritten :
    result (two .earnest .unknown)=some .earnest ∧
    result (two .unknown .earnest)=some .earnest ∧
    loss (two .earnest .unknown)=some (.taker,⟨10,0,10⟩,5) ∧
    result (two .advance .unknown)=some .advance ∧
    result (two .unknown .unknown)=some .advance ∧
    result (two .advance .earnest)=none ∧ result (two .earnest .advance)=none ∧
    result {letter with material:=⟨some (exhibit 1 .earnest .agreedText),
      some (exhibit 1 .unknown .witnesses)⟩} .special=some .earnest := by
  repeat' first | apply And.intro | rfl

theorem switches (f : File) (t d : Moment) (v : Use)
    (x y : Exhibit) (i : x.how=.agreedText) (j : y.how=.agreedText) :
    find v {f with material:=⟨some x,some y⟩} t d =
    find v {f with material:=⟨some y,some x⟩} t d := by
  cases h : available f.sale d x <;> cases g : available f.sale d y <;>
    cases p : x.supports <;> cases q : y.supports <;>
    simp [find,openCase,contrary,opposed,original,reading,readAs,written,Option.any,Option.filter,
      free,pressure,states,h,g,i,j,p,q]

theorem excluded (s p t d e k) (h : conflict s d e=true) (v a loss whenSet) :
    defaultParts v s p t d e k a loss=none ∧ afterDue s p t d e k whenSet loss=none := by
  simp [defaultParts,afterDue,h]

def later (x y : Intent) :=
  afterDue sale (transfer 10) ⟨9,1⟩ ⟨9,1⟩ (two x y).material .taker (some ⟨9,0⟩) 15

theorem blocked :
    later .advance .earnest=none ∧ later .earnest .advance=none ∧
    later .earnest .unknown=some (⟨10,0,10⟩,5) ∧
    later .unknown .earnest=some (⟨10,0,10⟩,5) ∧
    defaultParts .refundOnly sale (transfer 10) paidAt now (two .advance .earnest).material
      .taker none 15=none ∧
    defaultParts .refundOnly sale (transfer 10) paidAt now (two .earnest .advance).material
      .taker none 15=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Hearing
