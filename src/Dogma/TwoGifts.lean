import Dogma.SaleText
import Dogma.BothPositions



set_option autoImplicit false
namespace Dogma.Bilateral.Intent

inductive Aim where
  | give | accept | refuse | inReturn (other : Bond)
  deriving Repr, DecidableEq
structure Statement where
  byWhom : Person
  forWhat : Bond
  aim : Aim
  deriving Repr, DecidableEq
structure File where
  left : Bond
  right : Bond
  first : Item Delivery
  second : Item Delivery
  words : List Statement

  tied : Evidence

def proved (b : Bond) (x : Item Delivery) :=
  b.direct x && x.what.units==b.units && b.basis==.agreement
def received (f : File) :=
  proved f.left f.first && proved f.right f.second &&
    f.left.key != f.right.key && f.left.debtor != f.left.creditor &&
    f.left.creditor==f.right.debtor && f.left.debtor==f.right.creditor &&
    f.first.uid != f.second.uid && f.first.time != f.second.time &&
    f.first.uid != f.left.source && f.second.uid != f.left.source &&
    f.first.uid != f.right.source && f.second.uid != f.right.source

def said (f : File) (b : Bond) (p : Person) (a : Aim) :=
  (f.words.filter fun s => s.byWhom==p && s.forWhat==b)==[⟨p,b,a⟩]

def paired (f : File) :=
  said f f.left f.left.debtor (.inReturn f.right) &&
    said f f.right f.right.debtor (.inReturn f.left)
def donated (f : File) (b : Bond) :=
  said f b b.debtor .give && said f b b.creditor .accept

def dealing (f : File) :=
  received f && f.words.length==2 && f.tied==.yes && f.left.deal==f.right.deal && f.left.source==f.right.source &&
    paired f && Exchange.pair ⟨f.left,f.right,f.tied==.yes⟩
def separate (f : File) :=
  received f && f.words.length==4 && f.tied==.no && f.left.deal != f.right.deal && f.left.source != f.right.source &&
    donated f f.left && donated f f.right

theorem received_iff (f : File) : received f=true ↔
    Qualifies f.left f.first ∧ f.first.what.units=f.left.units ∧ f.left.basis=.agreement ∧
    Qualifies f.right f.second ∧ f.second.what.units=f.right.units ∧ f.right.basis=.agreement ∧
    f.left.key≠f.right.key ∧ f.left.debtor≠f.left.creditor ∧
    f.left.creditor=f.right.debtor ∧ f.left.debtor=f.right.creditor ∧
    f.first.uid≠f.second.uid ∧ f.first.time≠f.second.time ∧
    f.first.uid≠f.left.source ∧ f.second.uid≠f.left.source ∧
    f.first.uid≠f.right.source ∧ f.second.uid≠f.right.source := by
  simp [received,proved,direct_iff,and_assoc]

theorem bargain_iff (f : File) : dealing f=true ↔
    received f=true ∧ f.words.length=2 ∧ f.tied=.yes ∧ f.left.deal=f.right.deal ∧ f.left.source=f.right.source ∧
    said f f.left f.left.debtor (.inReturn f.right)=true ∧
    said f f.right f.right.debtor (.inReturn f.left)=true := by
  simp only [dealing,Bool.and_eq_true,beq_iff_eq,paired,and_assoc,Exchange.pair_iff]
  constructor
  · rintro ⟨a,j,t,b,c,d,e,_⟩; exact ⟨a,j,t,b,c,d,e⟩
  rintro ⟨a,j,t,b,c,d,e⟩
  obtain ⟨_,_,_,_,_,_,k,l,x,y,_⟩ := (received_iff f).mp a
  exact ⟨a,j,t,b,c,d,e,k,b,l,y,x,by simp [t]⟩

theorem gifts_iff (f : File) : separate f=true ↔
    received f=true ∧ f.words.length=4 ∧ f.tied=.no ∧ f.left.deal≠f.right.deal ∧ f.left.source≠f.right.source ∧
    said f f.left f.left.debtor .give=true ∧ said f f.left f.left.creditor .accept=true ∧
    said f f.right f.right.debtor .give=true ∧ said f f.right f.right.creditor .accept=true := by
  simp [separate,donated,and_assoc]

theorem inconsistent (f : File) (h : dealing f=true) : separate f=false := by
  have e := ((bargain_iff f).mp h).2.2.2.1
  simp [separate,e]

def movements (f : File) := [(f.first.uid,f.first.time,f.first.what),
  (f.second.uid,f.second.time,f.second.what)]

def fits (f : File) (xs : List Sale.Signed.Draft) (d : Sale.DealFile) :=
  f.left==Sale.transfer d.terms && f.right==Sale.fee d.terms &&
    d.events==[f.first,f.second] && (Sale.Signed.read xs d).isSome

def sale (f : File) (xs : List Sale.Signed.Draft) (d : Sale.DealFile) :=
  fits f xs d && f.first.time.through d.atTime && f.second.time.through d.atTime && dealing f

theorem price {f xs d} (h : sale f xs d=true) :
    Sale.Signed.creates d.signatures xs d.terms Sale.transfer ∧
    Sale.Signed.creates d.signatures xs d.terms Sale.fee ∧
    Exchange.Linked ⟨f.left,f.right,f.tied==.yes⟩ ∧ separate f=false := by
  simp only [sale,fits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,k⟩,_⟩,_⟩,p⟩ := h
  cases a : Sale.Signed.read xs d with
  | none => simp [a] at k
  | some r =>
    obtain ⟨u,v⟩ := Sale.Signed.bothDebts a
    exact ⟨u,v,(Exchange.pair_iff ..).mp ((Bool.and_eq_true ..).mp p).2,inconsistent f p⟩
end Dogma.Bilateral.Intent
