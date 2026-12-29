import Dogma.SwapKindsLink






set_option autoImplicit false
namespace Dogma.SwapKinds
open Bilateral.Intent (Statement)

structure Paper where
  left : Bond
  right : Bond
  made : Moment

  convey : Option Key
  words : List Statement
  deriving Repr, DecidableEq

def Paper.links (p : Paper) : List Bilateral.Link := [⟨p.left,.main⟩,⟨p.right,.main⟩]

def sayings (p : Paper) (a : Bond) :=
  p.words.filter (fun w => w.byWhom == a.debtor && w.forWhat == a)

def aims (p : Paper) :=
  sayings p p.left == [⟨p.left.debtor,p.left,.inReturn p.right⟩] &&
  sayings p p.right == [⟨p.right.debtor,p.right,.inReturn p.left⟩]

def Purposes (p : Paper) : Prop :=
  sayings p p.left = [⟨p.left.debtor,p.left,.inReturn p.right⟩] ∧
  sayings p p.right = [⟨p.right.debtor,p.right,.inReturn p.left⟩]

theorem aims_iff (p : Paper) : aims p = true ↔ Purposes p := by
  simp [aims,Purposes]



theorem oldAims (f : Bilateral.Intent.File) (m : Moment) (k : Option Key) :
    aims ⟨f.left,f.right,m,k,f.words⟩ = Bilateral.Intent.paired f := rfl

def isThing : Object → Bool
  | .thing _ => true
  | _ => false

def isMoney : Object → Bool
  | .money _ => true
  | _ => false

theorem thing_iff (o : Object) : isThing o = true ↔ ∃ i, o = .thing i := by
  cases o <;> simp [isThing]
theorem money_iff (o : Object) : isMoney o = true ↔ ∃ i, o = .money i := by
  cases o <;> simp [isMoney]


def content (p : Paper) : Bool :=
  let a := p.left
  let z := p.right
  a.key != z.key && a.deal == z.deal && a.debtor != a.creditor &&
    a.debtor == z.creditor && a.creditor == z.debtor && a.source == z.source &&
    a.basis == .agreement && z.basis == .agreement &&
    a.conduct == .doAct && z.conduct == .doAct &&
    isThing a.object && isMoney z.object && decide (0 < a.units) && decide (0 < z.units) &&
    p.convey == some a.key && aims p

def Features (p : Paper) : Prop :=
  Opposite p.left p.right ∧ p.left.source = p.right.source ∧
  p.left.basis = .agreement ∧ p.right.basis = .agreement ∧
  p.left.conduct = .doAct ∧ p.right.conduct = .doAct ∧
  (∃ i, p.left.object = .thing i) ∧ (∃ c, p.right.object = .money c) ∧
  0 < p.left.units ∧ 0 < p.right.units ∧ p.convey = some p.left.key ∧ Purposes p

theorem content_iff (p : Paper) : content p = true ↔ Features p := by
  simp [content,Features,Opposite,thing_iff,money_iff,aims_iff,and_assoc]



def Corresponds (p : Paper) (s : Sale.Terms) : Prop :=
  s.seller ≠ s.buyer ∧ s.articleKey ≠ s.priceKey ∧ 0 < s.price ∧ 0 < p.left.units ∧
  p.made = s.concluded ∧ p.convey = some s.articleKey ∧
  p.left = { Sale.transfer s with units := p.left.units } ∧
  p.right = Sale.fee s ∧ Purposes p

theorem corresponds_iff (p : Paper) : Features p ↔ ∃ s, Corresponds p s := by
  constructor
  · rintro ⟨⟨key,deal,diff,seller,buyer⟩,src,l,r,a,b,⟨i,thing⟩,⟨c,money⟩,n,m,t,w⟩
    let s : Sale.Terms := ⟨p.left.deal,p.left.source,p.made,p.left.debtor,p.left.creditor,
      i,c,p.right.units,p.left.key,p.right.key⟩
    refine ⟨s,diff,key,m,n,rfl,t,?_,?_,w⟩
    · simp only [s,Sale.transfer,←l,←a,←thing]
    · simp only [s,Sale.fee,deal,src,seller,buyer,←r,←b,←money]
  · rintro ⟨s,diff,key,m,n,_,t,g,f,w⟩
    have h : p.left.key = s.articleKey ∧ p.left.deal = s.deal ∧
        p.left.source = s.origin ∧ p.left.basis = .agreement ∧
        p.left.debtor = s.seller ∧ p.left.creditor = s.buyer ∧
        p.left.conduct = .doAct ∧ p.left.object = .thing s.thing := by
      rw [g]
      simp [Sale.transfer]
    obtain ⟨k,d,src,l,u,v,a,o⟩ := h
    refine ⟨?_,?_,l,?_,a,?_,⟨_,o⟩,⟨s.currency,?_⟩,n,?_,?_,w⟩ <;>
      simp [f,Sale.fee,Opposite,k,d,src,u,v,t,diff,key,m]



theorem claims {p : Paper} {s : Sale.Terms} (h : Corresponds p s) :
    p.left.matches ⟨s.buyer,s.seller,.doAct,.thing s.thing,p.left.units⟩ = true ∧
    p.right.matches ⟨s.seller,s.buyer,.doAct,.money s.currency,s.price⟩ = true ∧
    Bilateral.exchange s.deal s.seller s.buyer p.links (aims p) = true := by
  obtain ⟨diff,_,_,_,_,_,g,f,w⟩ := h
  have goals := (aims_iff _).mpr w
  refine ⟨?_,?_,?_⟩
  · rw [g]; simp [exact_request,Sale.transfer,Bond.answer]
  · rw [f]; exact (Sale.reciprocal s).2
  · rw [goals,Paper.links,g,f]
    simp [Bilateral.exchange,Bilateral.twoSided,Bilateral.existsLink,Sale.transfer,Sale.fee,
      diff,Ne.symm diff]



inductive Finding where
  | sale | excluded
  deriving Repr, DecidableEq

def assess (r : Reading) (p : Paper) (c : Clauses) : Option Finding :=
  if usableBoth p.left p.right c then
    some (if content p && linked r p.left p.right c then .sale else .excluded)
  else none



def Realizes (r : Reading) (p : Paper) (c : Clauses) (s : Sale.Terms) : Prop :=
  Corresponds p s ∧ Dependence r p.left p.right c

theorem sale_iff (r : Reading) (p : Paper) (c : Clauses) :
    assess r p c = some .sale ↔
      Known p.left p.right c ∧ ∃ s, Realizes r p c s := by
  have yes : assess r p c = some .sale ↔
      Known p.left p.right c ∧ Features p ∧ linked r p.left p.right c = true := by
    simp [assess,known_iff,content_iff]
  rw [yes]
  constructor
  · rintro ⟨k,f,b⟩
    obtain ⟨s,h⟩ := (corresponds_iff p).mp f
    exact ⟨k,s,h,(linked_iff r f.1 k).mp b⟩
  · rintro ⟨k,s,h,d⟩
    have f := (corresponds_iff p).mpr ⟨s,h⟩
    exact ⟨k,f,(linked_iff r f.1 k).mpr d⟩

theorem unknown_iff (r : Reading) (p : Paper) (c : Clauses) :
    assess r p c = none ↔ ¬ Known p.left p.right c := by
  simp [assess,known_iff]

theorem excluded_iff (r : Reading) (p : Paper) (c : Clauses) :
    assess r p c = some .excluded ↔
      Known p.left p.right c ∧ ∀ s, ¬ Realizes r p c s := by
  rw [← not_exists]
  have no := unknown_iff r p c
  have yes := sale_iff r p c
  cases h : assess r p c with
  | none =>
    have k := no.mp h
    simp [k]
  | some v =>
    have k : Known p.left p.right c := by
      rw [← known_iff]
      cases e : usableBoth p.left p.right c with
      | false => simp [assess,e] at h
      | true => rfl
    rw [h] at yes
    cases v <;> simp [k] at yes ⊢ <;> exact yes




def toIntent (r : Reading) (p : Paper) (c : Clauses) (a z : Item Delivery) :
    Bilateral.Intent.File :=
  ⟨p.left,p.right,a,z,p.words,
    if usableBoth p.left p.right c then
      Evidence.ofOption (some (linked r p.left p.right c)) else .unknown⟩

theorem dealing_iff (r : Reading) (p : Paper) (c : Clauses) (a z : Item Delivery)
    (f : Features p) (two : p.words.length = 2)
    (both : Bilateral.Intent.received (toIntent r p c a z) = true) :
    Bilateral.Intent.dealing (toIntent r p c a z) = true ↔ assess r p c = some .sale := by
  have w : Bilateral.Intent.paired (toIntent r p c a z) = true :=
    by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h⟩ := f
      exact (aims_iff p).mpr h
  rw [Bilateral.Intent.bargain_iff]
  unfold Bilateral.Intent.paired at w
  rw [Bool.and_eq_true] at w
  simp only [both,w.1,w.2,true_and,and_true]
  cases h : usableBoth p.left p.right c <;> cases l : linked r p.left p.right c <;>
    simp [toIntent,assess,h,l,Evidence.ofOption,two,f.1.2.1,f.2.1,(content_iff p).mpr f]

theorem noGifts (r : Reading) (p : Paper) (c : Clauses) (a z : Item Delivery)
    (f : Features p) : Bilateral.Intent.separate (toIntent r p c a z) = false := by
  rw [← Bool.not_eq_true,Bilateral.Intent.gifts_iff]
  simp [toIntent,f.1.2.1]

end Dogma.SwapKinds
