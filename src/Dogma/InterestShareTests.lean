import Dogma.InterestShare
set_option autoImplicit false

namespace Dogma.Cession.InterestShare.Tests
open Mail Defence
open Defence.Trials (early right)
open Mail.Trials (inbox payAt letter)

def box (sender : Person) := inbox [letter early sender 2 0]

def file (n : Nat := 35) (sender : Person := 3) : File :=
  ⟨right,box sender,[payAt 27 3 41 0 2],early,⟨3,6,true,true,n⟩,{},Votes.Trials.plain,[]⟩

def instant : Moment := ⟨1,0⟩
def q : Query :=
  ⟨.basis,.interest,⟨3,⟨0,3⟩,some ⟨1,2⟩,true,true,true⟩,instant,instant,
    ⟨3,1⟩,⟨4,0⟩,⟨4,1⟩,true,none⟩

def untilLetter := {q with learned:=instant,submitted:=⟨1,3⟩}
def penalty := {q with kind:=.damagesInterest}
def original := file 35

def portions (f : File) (v : Terms) (p : Query) :=
  (evaluate f v p).map fun a =>
    (a.share.prior.b.creditor,a.share.acquired.b.creditor,a.now,a.targetAtFiling,
      a.waitForProof,a.elapsed,a.excluded,a.objection)

def bases (p : Query) (v : Terms := {}) (f : File := original) :=
  (evaluate f v p).map (fun a => a.objection)

def pair : Pair := ⟨24,35⟩
def zero : Pair := ⟨0,0⟩
def rest : Base := ⟨24,35,0,41⟩


theorem permittedPart :
    record original=[payAt 27 3 41 0 2,Mail.Trials.changeOf early 35] ∧
    review right (box 3) q.submitted (record original)=none ∧
    portions original {} q=some (3,6,rest,6,false,59,pair,pair) ∧
    portions original {} untilLetter=some (3,6,rest,3,false,59,pair,pair) ∧
    portions (file 35 6) {} q=some (3,6,rest,6,true,59,pair,pair) ∧
    bases penalty=some pair ∧ bases {penalty with mode:=.held}=some pair ∧
    bases {q with kind:=.principal}=some zero ∧ bases {q with kind:=.other}=some zero := by
  repeat' first | apply And.intro | rfl

def sample : Answer := ⟨splitAt {right with b:={right.b with units:=59}} early 35,
  rest,rest,6,false,59,pair,pair,pair,pair⟩

theorem witness : PermittedAnswer original {} q sample ∧
    (∀ a, PermittedAnswer original {} q a → a=sample) := by
  have e : evaluate original {} q=some sample := rfl
  exact ⟨(evaluate_iff ..).mp e,fun a h => Option.some.inj (((evaluate_iff ..).mpr h).symm.trans e)⟩

def term (kind : Bundle.Link) (id : Key) : Bundle.Satellite :=
  {term:={key:=id,contract:=some .retain},deal:=17,primaryKey:=7,holder:=3,
   kind:=kind,since:=⟨0,0⟩}
def keep := term .creditInterest 51
def reserved : Terms := {fee:=some keep}
def both : Terms := {reserved with penalty:=some (term .lateInterest 52)}

theorem agreement :
    portions original reserved q=some (3,6,rest,6,false,59,pair,⟨59,0⟩) ∧
    bases untilLetter reserved=some ⟨59,0⟩ ∧ bases penalty reserved=some pair ∧
    bases penalty both=some ⟨59,0⟩ ∧ bases q both (file 59)=some ⟨59,0⟩ ∧
    bases q {fee:=some {keep with term:={keep.term with valid:=false}}}=some pair ∧
    bases q {fee:=some {keep with term:={keep.term with law:=some .convey}}}=some pair ∧
    bases q {fee:=some {keep with primaryKey:=8}}=none ∧
    bases q {fee:=some {keep with ended:=some early.date}}=none ∧
    bases q {fee:=some {keep with kind:=.lateInterest}}=none ∧
    bases q {reserved with penalty:=some (term .lateInterest 51)}=none := by
  repeat' first | apply And.intro | rfl

def during (p : Moment) := {q with period:=p,available:=p}
def ongoing (p : Moment) := {during p with barrier:={q.barrier with untilTime:=none}}
def after := ongoing ⟨2,1⟩
def fresh := {after with barrier:={after.barrier with against:=6,start:=⟨2,1⟩}}
def atNotice := ongoing ⟨2,0⟩
def laterReady := {q with available:=⟨2,1⟩}
def narrow := {laterReady with mode:=.held}

theorem dates :
    bases (during ⟨0,2⟩)=some zero ∧ bases (during ⟨0,3⟩)=some pair ∧
    bases (during ⟨1,1⟩)=some pair ∧ bases (during ⟨1,2⟩)=some zero ∧
    bases (ongoing early.date)=some pair ∧ bases (ongoing ⟨1,3⟩)=some pair ∧
    bases atNotice=some pair ∧ bases {atNotice with mode:=.held}=some pair ∧
    bases laterReady=some pair ∧ bases narrow=some ⟨24,0⟩ ∧
    bases narrow reserved=some ⟨59,0⟩ ∧
    (evaluate original {} narrow).map (·.exempted)=some pair ∧
    bases after=some ⟨24,0⟩ ∧ bases fresh=some ⟨0,35⟩ ∧
    bases fresh reserved=some ⟨35,0⟩ ∧
    bases {after with earlierGround:=some instant}=some pair ∧
    bases {after with earlierGround:=some ⟨0,2⟩}=some zero ∧
    bases {q with barrier:={q.barrier with against:=6}}=some zero ∧
    bases {q with barrier:={q.barrier with against:=8}}=some zero := by
  repeat' first | apply And.intro | rfl

def clock (p : Query) :=
  (evaluate original {} p).map (fun a => (a.elapsed,a.excluded,a.exempted,a.objection))

theorem cause :
    clock q=some (59,pair,pair,pair) ∧
    clock {q with proved:=false}=some (59,pair,pair,zero) ∧
    clock {q with barrier:={q.barrier with ready:=false}}=some (59,zero,zero,zero) ∧
    clock {q with barrier:={q.barrier with required:=false}}=some (59,zero,zero,zero) ∧
    clock {q with barrier:={q.barrier with indispensable:=false}}=some (59,zero,zero,zero) ∧
    clock {q with kind:=.principal}=some (59,pair,zero,zero) ∧
    clock (during early.date)=some (59,zero,zero,zero) ∧
    clock after=some (59,⟨24,0⟩,⟨24,0⟩,⟨24,0⟩) ∧
    clock fresh=some (59,⟨0,35⟩,⟨0,35⟩,⟨0,35⟩) := by
  repeat' first | apply And.intro | rfl

theorem limits :
    bases q {} (file 0)=none ∧ bases q {} (file 1)=some ⟨58,1⟩ ∧
    bases q {} (file 58)=some ⟨1,58⟩ ∧ bases q {} (file 59)=some ⟨0,59⟩ ∧
    bases q {} (file 60)=none ∧
    bases q {} {original with earlier:=[payAt 27 3 100 0 2]}=none ∧
    bases q {} {original with facts:={cashPartBan:=true}}=none ∧
    bases q {} {file 59 with facts:={cashPartBan:=true}}=some ⟨0,59⟩ ∧
    bases q {} {original with bargain:={original.bargain with willGive:=false}}=none ∧
    bases q {} {original with move:={early with debtor:=4}}=none ∧
    bases q {} {original with move:={early with next:=3}}=none ∧
    bases q {} {original with box:=inbox [{letter early 3 2 0 with sent:=⟨2,1⟩}]}=none ∧
    bases q {} {original with earlier:=[payAt early.id 3 41 0 2]}=none ∧
    bases {q with learned:=⟨4,1⟩}=some zero ∧
    bases {q with submitted:=⟨4,2⟩}=none ∧
    bases {q with submitted:=instant}=none ∧
    bases {q with period:=⟨4,1⟩}=none := by
  repeat' first | apply And.intro | rfl

def pay (id : Key) (side : Side) (who count : Nat) (t : Moment) :
    Item (Side × Delivery) := ⟨id,17,t,side,⟨7,2,who,.money 1,count⟩⟩
def allocated (side : Side) (who : Person) (t : Moment) (n : Nat := 35) :=
  {original with later:=[pay 50 side who n t]}

def comparison (f : File) :=
  (evaluate f {} atNotice).map fun a => (a.thenBase,a.now,a.objection)
def soldOff : Base := ⟨24,0,0,76⟩
def paidAt := allocated .sold 6 ⟨2,0⟩
def paidLater := allocated .sold 6 ⟨2,1⟩

theorem payments :
    comparison (allocated .sold 3 ⟨1,3⟩)=some (soldOff,soldOff,⟨24,0⟩) ∧
    comparison (allocated .sold 3 ⟨2,0⟩)=none ∧
    comparison (allocated .sold 3 ⟨2,1⟩)=some (rest,rest,pair) ∧
    comparison (allocated .kept 3 ⟨2,0⟩ 15)=
      some (⟨9,35,0,56⟩,⟨9,35,0,56⟩,⟨9,35⟩) ∧
    comparison (allocated .sold 6 ⟨2,0⟩ 15)=
      some (⟨24,20,0,56⟩,⟨24,20,0,56⟩,⟨24,20⟩) ∧
    comparison paidAt=some (soldOff,soldOff,⟨24,0⟩) ∧
    comparison paidLater=some (rest,soldOff,pair) ∧
    comparison {original with later:=[pay 50 .sold 6 35 ⟨1,3⟩,pay 51 .kept 3 24 ⟨1,4⟩]}=
      some (⟨0,0,0,100⟩,⟨0,0,0,100⟩,zero) ∧
    comparison {original with later:=[pay 50 .sold 6 35 ⟨1,3⟩,pay 50 .kept 3 24 ⟨1,4⟩]}=none ∧
    comparison (allocated .sold 3 early.date)=none := by
  repeat' first | apply And.intro | rfl



theorem notFinal :
    ¬∃ f : Option Base → Option Pair, ∀ x : File,
       f ((evaluate x {} atNotice).map (·.now))=bases atNotice {} x := by
  rintro ⟨f,h⟩
  have a : f (some soldOff)=some ⟨24,0⟩ := h paidAt
  have b : f (some soldOff)=some pair := h paidLater
  cases a.symm.trans b

theorem notOnlyPrincipal :
    ¬∃ f : Option Share → Option Pair, ∀ v : Terms,
      f ((evaluate original v q).map (·.share))=bases q v := by
  rintro ⟨f,h⟩
  have a : f (some sample.share)=some pair := h {}
  have b : f (some sample.share)=some ⟨59,0⟩ := h reserved
  cases a.symm.trans b

def mid (n : Nat) := {file n with earlier:=[payAt 27 3 41 1 1]}

theorem intervening :
    bases q {} (mid 35)=none ∧
    bases q {past:=some .kept} (mid 35)=some ⟨65,35⟩ ∧
    bases q {past:=some .sold} (mid 35)=some ⟨24,76⟩ ∧
    bases q {} (mid 59)=some ⟨0,100⟩ ∧
    bases (during ⟨1,1⟩) {} (mid 35)=some pair ∧
    clock {q with available:=⟨4,1⟩}=some (59,pair,pair,zero) ∧
    bases (during ⟨0,1⟩) {past:=some .sold}=some zero := by
  repeat' first | apply And.intro | rfl

def fullPayment (t : Moment) := {file 59 with later:=[pay 30 .sold 6 59 t]}

def combined (f : File) (p : Query) :=
  ((evaluate f {} p).map (·.objection.buyer),
    atPeriod p.mode right f.box (record f) p.kind p.barrier p.period
      p.available p.learned p.submitted p.asOf)

theorem regression :
    combined (file 59 6) q=(some 59,some 59) ∧
    combined (file 59 6) {penalty with mode:=.held}=(some 59,some 59) ∧
    combined (file 59) {q with kind:=.principal}=(some 0,some 0) ∧
    combined (file 59) {q with barrier:={q.barrier with ready:=false}}=(some 0,some 0) ∧
    combined (file 59) (during ⟨1,2⟩)=(some 0,some 0) ∧
    combined (mid 59) q=(some 100,some 100) ∧
    combined (fullPayment ⟨2,0⟩) atNotice=(some 0,some 0) ∧
    combined (fullPayment ⟨2,1⟩) atNotice=(some 59,some 59) ∧
    Defence.Trials.thenDue 4 100=some 0 ∧ Defence.Trials.thenDue 5 100=some 100 ∧
    Defence.Trials.thenDue 2 40=some 60 ∧ Defence.Trials.afterTwo .basis=some true := by
  repeat' first | apply And.intro | rfl




theorem window (p : Moment) (k : Defence.Kind) (kind : Interest k) :
    Grounds original {during p with kind:=k} ↔
      (Moment.mk 0 3).through p=true ∧ p.earlier (Moment.mk 1 2)=true := by
  simp only [Grounds,kind,true_and,delay,obstacle,Causal,Query.ground,during,original,file,
    right,Mail.Trials.bare,Cession.Trials.claim,q,Option.getD,Option.some.injEq,
    Bool.eq_false_iff,
    Moment.through_iff,Moment.before_iff]
  simp
  rw [←Bool.not_eq_true,Moment.through_iff]
  simp only
  omega

theorem exactTime :
    clock {q with earlierGround:=some instant}=some (59,pair,pair,pair) ∧
    bases q {} {original with original:={right with terms:={right.terms with due:=instant}}}=some zero ∧
    bases {atNotice with barrier:={atNotice.barrier with against:=6,start:=⟨2,0⟩}}=some ⟨0,35⟩ ∧
    bases {q with submitted:=early.date,learned:=early.date}=some pair ∧
    bases {after with earlierGround:=some instant,mode:=.held}=some ⟨24,0⟩ ∧
    bases after {} {original with box:=inbox []}=some pair ∧
    bases fresh {} {original with box:=inbox []}=some zero := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.InterestShare.Tests
