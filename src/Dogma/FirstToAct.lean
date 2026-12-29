import Dogma.SwapKinds
import Dogma.ExchangeTime
import Dogma.ExchangeRatio





set_option autoImplicit false
namespace Dogma.FirstToAct
open SwapKinds Exchange.Dependency

inductive Side where | goods | cash
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .goods => .cash
  | .cash => .goods

structure Draft where
  version : Key
  convey : Option Key
  clauses : Clauses
  goodsLast : Option Nat
  cashLast : Option Nat
  days : Nat
  change : ExchangeTime.Change
  allocation : ExchangeTime.Ratio.Terms
  deriving DecidableEq, Repr

abbrev Offer := Item (Bilateral.Intent.Written.Signed Draft)

structure Acceptance where
  goodsOffer : Key
  cashOffer : Key
  vote : Option Origin.Consent
  deriving DecidableEq, Repr

structure Papers where
  goods : Offer
  cash : Offer
  act : Item Acceptance
  deriving DecidableEq, Repr

def Papers.text (p : Papers) := p.goods.what.text
def Papers.paper (p : Papers) : Paper :=
  ⟨p.goods.what.will.forWhat,p.cash.what.will.forWhat,p.act.time,p.text.convey,
    [p.goods.what.will,p.cash.what.will]⟩

def Papers.bond (p : Papers) : Side → Bond
  | .goods => p.paper.left
  | .cash => p.paper.right

def Papers.condition (p : Papers) : Side → Term
  | .goods => p.text.clauses.onLeft
  | .cash => p.text.clauses.onRight

def Papers.last (p : Papers) : Side → Option Nat
  | .goods => p.text.goodsLast
  | .cash => p.text.cashLast

def Papers.assembly (p : Papers) : Origin.Assembly :=
  ⟨p.paper.left.debtor,p.paper.right.debtor,[],p.text.version,
    [⟨p.goods.what.will.byWhom,p.goods.what.text.version⟩,
     ⟨p.cash.what.will.byWhom,p.cash.what.text.version⟩]⟩

def signed (p : Papers) :=
  Bilateral.Intent.Written.exactWords ⟨p.goods.what,p.cash.what⟩ p.text
    ⟨p.paper.left.debtor,p.paper.left,.inReturn p.paper.right⟩
    ⟨p.paper.right.debtor,p.paper.right,.inReturn p.paper.left⟩

def agreed (p : Papers) :=
  signed p && content p.paper && Origin.concord p.assembly &&
  p.goods.deal == p.act.deal && p.cash.deal == p.act.deal &&
  p.act.deal == p.paper.left.deal && p.act.uid == p.paper.left.source &&
  p.goods.uid != p.cash.uid && p.goods.uid != p.act.uid && p.cash.uid != p.act.uid &&
  p.goods.time.earlier p.act.time && p.cash.time.earlier p.act.time &&
  p.act.what.goodsOffer == p.goods.uid && p.act.what.cashOffer == p.cash.uid &&
  (p.act.what.vote == some ⟨p.paper.left.debtor,p.text.version⟩ ||
   p.act.what.vote == some ⟨p.paper.right.debtor,p.text.version⟩)

def Assent (p : Papers) : Prop :=
  p.goods.what = ⟨p.text,⟨p.paper.left.debtor,p.paper.left,.inReturn p.paper.right⟩⟩ ∧
  p.cash.what = ⟨p.text,⟨p.paper.right.debtor,p.paper.right,.inReturn p.paper.left⟩⟩ ∧
  Features p.paper ∧ Origin.Agreed p.assembly ∧
  p.goods.deal = p.act.deal ∧ p.cash.deal = p.act.deal ∧
  p.act.deal = p.paper.left.deal ∧ p.act.uid = p.paper.left.source ∧
  p.goods.uid ≠ p.cash.uid ∧ p.goods.uid ≠ p.act.uid ∧ p.cash.uid ≠ p.act.uid ∧
  p.goods.time.earlier p.act.time = true ∧ p.cash.time.earlier p.act.time = true ∧
  p.act.what.goodsOffer = p.goods.uid ∧ p.act.what.cashOffer = p.cash.uid ∧
  (p.act.what.vote = some ⟨p.paper.left.debtor,p.text.version⟩ ∨
   p.act.what.vote = some ⟨p.paper.right.debtor,p.text.version⟩)

theorem agreed_iff (p : Papers) : agreed p = true ↔ Assent p := by
  simp [agreed,signed,Bilateral.Intent.Written.exactWords,Assent,content_iff,
    Origin.concord_iff,and_assoc]


def creates (p : Papers) (b : Bond) :=
  Origin.Specific.meeting p.assembly [⟨p.text.version,none,.create b⟩] none (.create b) =
    some (.established b)

theorem bothCreated (p : Papers) (h : Assent p) :
    creates p p.paper.left ∧ creates p p.paper.right := by
  obtain ⟨_,_,f,a,_⟩ := h
  obtain ⟨o,_,l,r,_,_,_,_,n,m,_⟩ := f
  have one : p.paper.left.debtor ∈ p.assembly.people := by
    simp [Papers.assembly,Origin.Assembly.people]
  have two : p.paper.right.debtor ∈ p.assembly.people := by
    simp [Papers.assembly,Origin.Assembly.people]
  have v : p.assembly.draft = p.text.version := rfl
  constructor
  · apply (Origin.Specific.meeting_iff ..).mpr
    exact ⟨by simp [v],⟨⟨o.2.2.1,a,one,by rw [o.2.2.2.2]; exact two⟩,l⟩,n,rfl⟩
  · apply (Origin.Specific.meeting_iff ..).mpr
    exact ⟨by simp [v],⟨⟨o.reverse.2.2.1,a,two,by rw [← o.2.2.2.1]; exact one⟩,r⟩,m,rfl⟩


def floorAt (face : Nat) (b : Bool) : Term → Nat
  | .outside => if b then 0 else face+1
  | .receive _ k => k
  | .both x y => max (floorAt face b x) (floorAt face b y)
  | .either x y => min (floorAt face b x) (floorAt face b y)

theorem floor_iff (face : Nat) (b : Bool) (e : Term) (n : Nat) (le : n ≤ face) :
    floorAt face b e ≤ n ↔ test b n e = true := by
  induction e with
  | outside => cases b <;> simp [floorAt,test] <;> omega
  | receive => simp [floorAt,test]
  | both x y u v => simp [floorAt,test,Nat.max_le,u,v]
  | either x y u v =>
    simp only [floorAt,test,Bool.or_eq_true,← u,← v]
    omega

def thresholdFor (p : Papers) (b : Bool) (s : Side) :=
  floorAt (p.bond s).units b (p.condition s.other)




def leads (p : Papers) (b : Bool) (s : Side) :=
  agreed p && decide (0 < p.text.days) &&
  usableBoth p.paper.left p.paper.right p.text.clauses &&
  test b 0 (p.condition s) &&
  effect .required (p.bond s) (p.bond s.other) (p.condition s.other) &&
  test b (p.bond s).units (p.condition s.other)

def First (p : Papers) (b : Bool) (s : Side) : Prop :=
  Assent p ∧ 0 < p.text.days ∧ Known p.paper.left p.paper.right p.text.clauses ∧
  test b 0 (p.condition s) = true ∧
  Reacts .required (p.bond s) (p.condition s.other) ∧
  test b (p.bond s).units (p.condition s.other) = true

theorem leads_iff (p : Papers) (b : Bool) (s : Side) :
    leads p b s = true ↔ First p b s := by
  simp only [leads,Bool.and_eq_true,agreed_iff,decide_eq_true_eq,known_iff,effect_iff,
    First,and_assoc]
  refine ⟨fun ⟨a,d,k,t,_,_,r,u⟩ => ⟨a,d,k,t,r,u⟩,?_⟩
  rintro ⟨a,d,k,t,r,u⟩
  have o := a.2.2.1.1
  cases s
  · exact ⟨a,d,k,t,o,k.2.1,r,u⟩
  · exact ⟨a,d,k,t,o.reverse,k.1.1,r,u⟩

theorem threshold_iff (p : Papers) (b : Bool) (s : Side) (h : First p b s) (k : Nat) :
    thresholdFor p b s = k ↔ 0 < k ∧ k ≤ (p.bond s).units ∧
      test b k (p.condition s.other) = true ∧
      ∀ n, n < k → test b n (p.condition s.other) = false := by
  obtain ⟨_,_,_,_,⟨need,_⟩,u⟩ := h
  have rule (n : Nat) (l : n ≤ (p.bond s).units) :
      thresholdFor p b s ≤ n ↔ test b n (p.condition s.other) = true :=
    floor_iff _ _ _ _ l
  have le := (rule _ (Nat.le_refl _)).mpr u
  have yes := (rule _ le).mp (Nat.le_refl _)
  constructor
  · rintro rfl
    refine ⟨need b _ le yes,le,yes,?_⟩
    intro n lt
    rw [← Bool.not_eq_true,← rule n (by omega)]
    omega
  · rintro ⟨_,l,z,m⟩
    have top := (rule _ l).mpr z
    exact Nat.le_antisymm top (Nat.le_of_not_gt fun lt => by rw [m _ lt] at yes; contradiction)

theorem exclusive (p : Papers) (b : Bool) (s : Side) (h : First p b s) :
    ¬ First p b s.other := by
  intro opposite
  have bad := h.2.2.2.2.1.1 b 0 (Nat.zero_le _) opposite.2.2.2.1
  exact Nat.lt_irrefl 0 bad

def select (p : Papers) (b : Bool) : Option Side :=
  if leads p b .goods then some .goods
  else if leads p b .cash then some .cash else none

theorem select_iff (p : Papers) (b : Bool) (s : Side) :
    select p b = some s ↔ First p b s := by
  cases g : leads p b .goods
  · cases s <;> simp [select,g,← leads_iff]
  · have no : ¬ First p b .cash := exclusive p b .goods ((leads_iff ..).mp g)
    cases s <;> simp [select,g,no,(leads_iff ..).mp g]

theorem unassigned (p : Papers) (b : Bool) :
    select p b = none ↔ ∀ s, ¬ First p b s := by
  simp only [← select_iff]
  cases select p b <;> simp

theorem source (p : Papers) (b : Bool) (s : Side) (h : select p b = some s) :
    creates p (p.bond s) ∧ creates p (p.bond s.other) ∧
    assess .required p.paper p.text.clauses = some .sale ∧
    (p.bond s).source = p.act.uid ∧ (p.bond s).creditor = (p.bond s.other).debtor := by
  obtain ⟨a,_,k,_,r,_⟩ := (select_iff ..).mp h
  have made := bothCreated p a
  have f := a.2.2.1
  have key := a.2.2.2.2.2.2.2.1
  obtain ⟨v,c⟩ := (corresponds_iff ..).mp f
  cases s
  · exact ⟨made.1,made.2,(sale_iff ..).mpr ⟨k,v,c,.inr r⟩,key.symm,f.1.2.2.2.2⟩
  · exact ⟨made.2,made.1,(sale_iff ..).mpr ⟨k,v,c,.inl r⟩,f.2.1.symm.trans key.symm,
      f.1.2.2.2.1.symm⟩

theorem noBuyer (p : Papers) (b : Bool)
    (free : ∃ v, test v 0 p.text.clauses.onLeft = true) :
    select p b ≠ some .cash := by
  rintro h
  obtain ⟨v,z⟩ := free
  exact Nat.lt_irrefl 0 (((select_iff ..).mp h).2.2.2.2.1.1 v 0 (Nat.zero_le _) z)

end Dogma.FirstToAct
