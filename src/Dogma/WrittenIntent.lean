import Dogma.TwoGifts
import Dogma.Distinct




set_option autoImplicit false
namespace Dogma.Bilateral.Intent.Written
open Sale (DealFile)
open Sale.Signed (Draft)

structure Pair (α : Type) where
  first : α
  second : α
  deriving Repr, DecidableEq

structure Signed (α : Type) where
  text : α
  will : Statement
  deriving Repr, DecidableEq

def exactWords {α : Type} [DecidableEq α] (p : Pair (Signed α)) (d : α)
    (s t : Statement) : Bool :=
  decide (p.first=⟨d,s⟩ ∧ p.second=⟨d,t⟩)

def saleText (d : DealFile) : Draft := ⟨d.signatures.draft,d.terms⟩

def words (f : File) (d : DealFile) (p : Pair (Signed Draft)) :=
  exactWords p (saleText d) ⟨f.left.debtor,f.left,.inReturn f.right⟩
    ⟨f.right.debtor,f.right,.inReturn f.left⟩

def fitsBoth (f : File) (xs : List Draft) (d : DealFile) :=
  f.left==Sale.transfer d.terms && f.right==Sale.fee d.terms &&
    (d.events==[f.first,f.second] || d.events==[f.second,f.first]) &&
    (Sale.Signed.read xs d).isSome && f.first.time.through d.atTime &&
    f.second.time.through d.atTime && d.signatures.rest.isEmpty &&
    Many.distinct (d.signatures.votes.map Origin.Consent.actor) &&
    d.signatures.votes.all (fun v => decide (v.actor ∈ d.signatures.people))

def purchase (f : File) (xs : List Draft) (d : DealFile) (p : Pair (Signed Draft)) :=
  words f d p && fitsBoth f xs d && dealing f

theorem purchase_iff (f xs d p) :
    purchase f xs d p=true ↔
    p.first=⟨saleText d,⟨f.left.debtor,f.left,.inReturn f.right⟩⟩ ∧
    p.second=⟨saleText d,⟨f.right.debtor,f.right,.inReturn f.left⟩⟩ ∧
    fitsBoth f xs d=true ∧ dealing f=true := by
  simp [purchase,words,exactWords,and_assoc]

theorem sameVersion {f xs d p g ys e}
    (h : purchase f xs d p=true) (k : purchase g ys e p=true) :
    d.signatures.draft=e.signatures.draft ∧ d.terms=e.terms := by
  have a := ((purchase_iff ..).mp h).1
  have b := ((purchase_iff ..).mp k).1
  have eq : saleText d=saleText e := (congrArg Signed.text (a.symm.trans b))
  exact ⟨congrArg Draft.number eq,congrArg Draft.content eq⟩

theorem exchange {f xs d p} (h : purchase f xs d p=true) :
    Sale.Signed.creates d.signatures xs d.terms Sale.transfer ∧
    Sale.Signed.creates d.signatures xs d.terms Sale.fee ∧
    (d.events=[f.first,f.second] ∨ d.events=[f.second,f.first]) ∧
    Exchange.Linked ⟨f.left,f.right,f.tied==.yes⟩ ∧ separate f=false := by
  obtain ⟨_,_,m,z⟩ := (purchase_iff ..).mp h
  simp only [fitsBoth,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨_,order⟩,ok⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := m
  cases e : Sale.Signed.read xs d with
  | none => simp [e] at ok
  | some r =>
    obtain ⟨a,b⟩ := Sale.Signed.bothDebts e
    exact ⟨a,b,order,(Exchange.pair_iff ..).mp ((Bool.and_eq_true ..).mp z).2,inconsistent f z⟩

structure Gift where
  draft : Key
  atTime : Moment
  debt : Bond
  deriving Repr, DecidableEq

def gift (xs : List Gift) (b : Bond) (e : Item Delivery) (p : Pair (Signed Gift)) :=
  let g := p.first.text
  g.debt==b && g.atTime.through e.time &&
    (xs.filter fun a => a.draft==g.draft)==[g] &&
    exactWords p g ⟨b.debtor,b,.give⟩ ⟨b.creditor,b,.accept⟩

def gifts (f : File) (xs : List Gift) (u v : Pair (Signed Gift)) :=
  separate f && u.first.text.draft != v.first.text.draft &&
    gift xs f.left f.first u && gift xs f.right f.second v

theorem linkedGift (xs b e p) : gift xs b e p=true ↔
    p.first.text.debt=b ∧ p.first.text.atTime.through e.time=true ∧
    (xs.filter fun a => a.draft==p.first.text.draft)=[p.first.text] ∧
    p.first.will=⟨b.debtor,b,.give⟩ ∧
    p.second=⟨p.first.text,⟨b.creditor,b,.accept⟩⟩ := by
  cases p with | mk a c =>
    cases a
    simp [gift,exactWords,and_assoc]

theorem apart (f xs u v) :
    gifts f xs u v=true ↔ separate f=true ∧ u.first.text.draft≠v.first.text.draft ∧
    gift xs f.left f.first u=true ∧ gift xs f.right f.second v=true := by
  simp [gifts,and_assoc]

end Dogma.Bilateral.Intent.Written
