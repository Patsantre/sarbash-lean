import Dogma.PromiseReceipts



set_option autoImplicit false
namespace Dogma.Personal.Promise.PublicPrice
open Receipts

def cover (o : PublicOrder) (id : Key) : Cover :=
  let a := o.purchase
  let i : Instrument :=
    {id:=id,debtor:=o.buyer,creditor:=o.supplier,surety:=o.authority,formation:=.byLaw true,
     scope:=.specified a.priceKey,effectiveFrom:=a.concluded.day,covers:=fun k => k==.principal}
  ⟨i,.document a.deal,[Sale.fee a],[a.deal],a.concluded,0⟩



def after (s : Sale.Terms) (xs : List (Item Delivery)) :=
  xs.all fun e => s.concluded.earlier e.time && e.uid != s.origin

def run (o : PublicOrder) (id : Key) (f : File) (t : Moment) (xs : List (Item Delivery)) :=
  if o.secures f.debt == some o.authority && f.born == o.purchase.concluded && after o.purchase xs then
    evaluate (cover o id) f o.purchase.currency t xs
  else none

theorem run_iff (o id f t xs z) :
    run o id f t xs=some z ↔
    (o.secures f.debt=some o.authority ∧ f.born=o.purchase.concluded ∧
      ∀ e ∈ xs, o.purchase.concluded.earlier e.time=true ∧ e.uid≠o.purchase.origin) ∧
    evaluate (cover o id) f o.purchase.currency t xs=some z := by
  unfold run
  simp only [Bool.and_eq_true,beq_iff_eq,after,List.all_eq_true,bne_iff_ne,and_assoc]
  split
  · rename_i h
    exact ⟨fun e => ⟨h.1,h.2.1,h.2.2,e⟩,fun x => x.2.2.2⟩
  · rename_i h
    constructor
    · intro e; cases e
    · rintro ⟨g,k,p,_⟩; exact False.elim (h ⟨g,k,p⟩)

theorem exactDemand (o id f t xs z) (h : run o id f t xs=some z) (r : Suit) :
    z.request=some r ↔
    ∃ paid, Received f.debt t xs paid ∧
      Within (cover o id) (remaining f o.purchase.currency paid) t ∧
      paid<o.purchase.price ∧
      r=⟨o.supplier,o.authority,id,o.purchase.priceKey,.money o.purchase.currency,
        o.purchase.price-paid⟩ := by
  obtain ⟨⟨s,_⟩,ev⟩ := (run_iff ..).mp h
  have fee := ((price ..).mp s).2.2.2.2.2.2.1
  have size : f.debt.units=o.purchase.price := by rw [fee]; rfl
  have key : f.debt.key=o.purchase.priceKey := by rw [fee]; rfl
  rw [stillDue _ _ _ _ _ _ _ ev]
  simp only [size,key,amount,prepare,cover,Option.map,Option.getD,Nat.min_self]
  apply exists_congr
  intro n
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · exact fun g => ⟨g.1,g.2.2⟩
  · exact fun g => ⟨g.1,by omega,g.2⟩

theorem admitted (o id f t xs z) (h : run o id f t xs=some z)
    (a : Origin.Assembly) (agree : Origin.Agreed a)
    (seller : a.first=o.purchase.seller) (buyer : a.second=o.purchase.buyer) :
    Sale.admitted ⟨o.purchase,a,xs,t⟩=true := by
  obtain ⟨⟨s,b,k⟩,ev⟩ := (run_iff ..).mp h
  obtain ⟨_,_,_,_,ne,pos,_⟩ := (price ..).mp s
  obtain ⟨⟨_,_,_,time,trace,_⟩,_⟩ := (evaluate_iff ..).mp ev
  rw [b] at time
  exact (Sale.admission _).mpr ⟨agree,seller,buyer,Ne.symm ne,pos,time,trace,
    fun e p _ => k e p⟩

theorem jointRun (o id f t xs z) (a : Origin.Assembly)
    (agree : Origin.Agreed a) (seller : a.first=o.purchase.seller) (buyer : a.second=o.purchase.buyer) :
    run o id f t xs=some z ↔
      o.secures f.debt=some o.authority ∧ f.born=o.purchase.concluded ∧
      Sale.admitted ⟨o.purchase,a,xs,t⟩=true ∧
      evaluate (cover o id) f o.purchase.currency t xs=some z := by
  constructor
  · intro h
    obtain ⟨⟨s,b,_⟩,ev⟩ := (run_iff ..).mp h
    exact ⟨s,b,admitted _ _ _ _ _ _ h a agree seller buyer,ev⟩
  · rintro ⟨s,b,j,ev⟩
    obtain ⟨_,_,_,_,_,_,_,k⟩ := (Sale.admission _).mp j
    obtain ⟨⟨_,_,_,_,_,payments⟩,_⟩ := (evaluate_iff ..).mp ev
    have fee := ((price ..).mp s).2.2.2.2.2.2.1
    refine (run_iff ..).mpr ⟨⟨s,b,?_⟩,ev⟩
    intro e g
    apply k e g
    have q := (payments e g).1.1
    rw [fee] at q
    exact q

def file : File := ⟨goodsPrice,goods.concluded,some ⟨3,1⟩⟩
def wire (n k pos : Nat) (toWhom := 1) : Item Delivery :=
  ⟨k,11,⟨2,pos⟩,⟨7,0,toWhom,.money 1,n⟩⟩
def test (xs : List (Item Delivery)) (o := purchase) (f := file) (t := Moment.mk 3 1) :=
  (run o 41 f t xs).map fun z => z.request

theorem casesOfPrice :
    test []=some (some ⟨1,2,41,7,.money 1,70⟩) ∧
    test [wire 30 8 1]=some (some ⟨1,2,41,7,.money 1,40⟩) ∧
    test [wire 30 8 1] purchase file ⟨3,0⟩=some none ∧
    test [wire 30 8 1,wire 40 9 2]=some none ∧
    test [wire 30 8 1,wire 40 8 2]=none ∧
    test [wire 30 8 1 2]=none ∧
    test [] {purchase with publicUse:=false}=none ∧
    test [] purchase {file with debt:={file.debt with basis:=.injury}}=none ∧
    test [] purchase {file with debt:={file.debt with conduct:=.abstain}}=none := by
  repeat' first | apply And.intro | rfl

def onDay (pos : Nat) := {wire 30 8 1 with time:=⟨goods.concluded.day,pos⟩}
def deal : Origin.Assembly := ⟨1,0,[],1,[⟨1,1⟩,⟨0,1⟩]⟩

theorem strict :
    test [wire 30 goods.origin 1]=none ∧
    test [onDay 0]=none ∧ test [onDay 1]=none ∧
    test [onDay 2]=some (some ⟨1,2,41,7,.money 1,40⟩) ∧
    test [wire 7 8 1,wire 23 9 2]=some (some ⟨1,2,41,7,.money 1,40⟩) ∧
    test [wire 7 8 1,wire 23 9 2,wire 40 10 3]=some none ∧
    Sale.admitted ⟨goods,deal,[onDay 1],⟨3,1⟩⟩=false ∧
    Sale.admitted ⟨goods,deal,[wire 30 goods.origin 1],⟨3,1⟩⟩=false ∧
    Sale.admitted ⟨goods,deal,[onDay 2],⟨3,1⟩⟩=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Promise.PublicPrice
