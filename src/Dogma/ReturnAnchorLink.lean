import Dogma.ReturnAnchor






set_option autoImplicit false
namespace Dogma.ReturnAnchor
open Backing Obligations.Security

inductive Rule where
  | risk | performance | joint | lapse
  deriving DecidableEq, Repr


inductive Limit where
  | unlimited
  | upTo (unit : Object) (n : Nat)
  | unspecified
  deriving DecidableEq, Repr

def Limit.cap : Limit → Option Nat
  | .upTo _ n => some n
  | _ => none




structure Pledge where
  id : Key
  asset : Object
  provider : Person
  effective : Bool
  terms : List Relation
  limit : Limit

def instrument (p : Pledge) (r : Relation) : Paper :=
  ⟨r.link,r.method,p.effective,p.limit.cap,false,false⟩

def test (p : Pledge) (b : Bond) (r : Relation) :=
  r.main == b && r.method == .pledge && r.provider == p.provider && attaches r &&
    (instrument p r).recognizes b.key .contract && p.limit.cap != some 0

def signed (p : Pledge) (b : Bond) := p.terms.any (test p b)

def BoundTo (p : Pledge) (b : Bond) : Prop :=
  ∃ r ∈ p.terms, r.main = b ∧ r.method = .pledge ∧ r.provider = p.provider ∧
    Tied r ∧ p.effective = true ∧ p.limit.cap ≠ some 0

theorem signed_iff (p b) : signed p b = true ↔ BoundTo p b := by
  simp only [signed,List.any_eq_true,test,Bool.and_eq_true,beq_iff_eq,attaches_iff,
    bne_iff_ne,BoundTo,and_assoc]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨h,m,g,t,i,u⟩
    exact ⟨h,m,g,t,by simpa [instrument,Instrument.recognizes,m,t.2.1,h] using i,u⟩
  · rintro ⟨h,m,g,t,e,u⟩
    exact ⟨h,m,g,t,by simp [instrument,Instrument.recognizes,m,t.2.1,h,e],u⟩

def linked (v : Rule) (f : File) (p : Pledge) : Bool :=
  match v with
  | .risk => signed p f.book.second
  | .performance => signed p f.book.first
  | .joint => signed p f.book.first && signed p f.book.second
  | .lapse => false

def Link (v : Rule) (f : File) (p : Pledge) : Prop :=
  match v with
  | .risk => BoundTo p f.book.second
  | .performance => BoundTo p f.book.first
  | .joint => BoundTo p f.book.first ∧ BoundTo p f.book.second
  | .lapse => False

theorem link_iff (v f p) : linked v f p = true ↔ Link v f p := by
  cases v <;> simp [linked,Link,signed_iff]


theorem difference (f p) :
    (linked .risk f p ≠ linked .performance f p) ↔
    (BoundTo p f.book.second ∧ ¬BoundTo p f.book.first) ∨
    (BoundTo p f.book.first ∧ ¬BoundTo p f.book.second) := by
  simp only [linked,←signed_iff]
  cases signed p f.book.first <;> cases signed p f.book.second <;> decide

theorem prior (v f p) (e : Exchange f) (l : Link v f p) :
    p.effective = true ∧ p.limit.cap ≠ some 0 ∧
    ∃ r ∈ p.terms, r.main.source = f.book.first.source ∧ r.main.basis = .agreement ∧
      (r.main = f.book.first ∨ r.main = f.book.second) ∧
      r.method = .pledge ∧ r.provider = p.provider ∧ Tied r ∧
      (instrument p r).recognizes r.main.key .contract = true := by
  obtain ⟨_,_,doc,ba,bb,_⟩ := e
  have ex : ∃ b, (b = f.book.first ∨ b = f.book.second) ∧ BoundTo p b := by
    cases v with
    | risk => exact ⟨_,.inr rfl,l⟩
    | performance => exact ⟨_,.inl rfl,l⟩
    | joint => exact ⟨_,.inl rfl,l.1⟩
    | lapse => contradiction
  obtain ⟨b,s,r,m,h,k,g,t,ef,u⟩ := ex
  have facts : b.source = f.book.first.source ∧ b.basis = .agreement := by
    rcases s with rfl|rfl
    · exact ⟨rfl,ba⟩
    · exact ⟨doc.symm,bb⟩
  refine ⟨ef,u,r,m,h ▸ facts.1,h ▸ facts.2,by rw [h]; exact s,k,g,t,?_⟩
  simp [instrument,Instrument.recognizes,k,t.2.1,ef]

theorem foreign (v f p) (e : Exchange f)
    (other : ∀ r ∈ p.terms, r.main.source ≠ f.book.first.source) :
    linked v f p = false := by
  cases h : linked v f p with
  | false => rfl
  | true =>
    obtain ⟨_,_,r,m,d,_⟩ := prior v f p e ((link_iff ..).mp h)
    exact False.elim (other r m d)

theorem directions (f p b a) (h : Listed f b a) :
    (Link .risk f p → ∃ r ∈ p.terms, r.main.debtor = b.debtor ∧
      r.beneficiary = b.creditor ∧ r.main.object = .money f.currency) ∧
    (Link .performance f p → ∃ r ∈ p.terms, r.main.debtor = b.creditor ∧
      r.beneficiary = b.debtor ∧ r.main.object = b.object ∧ r.beneficiary ≠ b.creditor) := by
  obtain ⟨_,_,_,_,_,de,cr,obj,_⟩ := original _ _ _ h
  obtain ⟨e,ok,_⟩ := (owed_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,right,money,_⟩ := e
  have ad : f.book.first.debtor = f.book.second.creditor := ok.2.2.1
  have ac : f.book.first.creditor = f.book.second.debtor := ok.2.2.2.1
  constructor
  · rintro ⟨r,m,k,_,_,t,_⟩
    exact ⟨r,m,by rw [k,de],by rw [t.2.2.2.1,k,cr],by rw [k,money]⟩
  · rintro ⟨r,m,k,_,_,t,_⟩
    refine ⟨r,m,by rw [k,ad,cr],by rw [t.2.2.2.1,k,ac,de],by rw [k,right,obj],?_⟩
    rw [t.2.2.2.1,cr,← ad,← k]
    exact Ne.symm t.1




theorem risk_iff (f p b a) (h : Listed f b a) :
    linked .risk f p = true ↔
    ∃ d, (d = f.book.first ∨ d = f.book.second) ∧ BoundTo p d ∧
      d.debtor = b.debtor ∧ d.creditor = b.creditor := by
  obtain ⟨_,_,_,_,_,de,cr,_⟩ := original f b a h
  rw [link_iff,Link]
  constructor
  · exact fun k => ⟨_,.inr rfl,k,de.symm,cr.symm⟩
  · rintro ⟨d,hb,g,hd,_⟩
    rcases hb with rfl|rfl
    · obtain ⟨_,ok,_⟩ := (owed_iff ..).mp h
      obtain ⟨r,_,eq,_,_,t,_⟩ := g
      have flip : f.book.first.creditor = f.book.second.debtor := ok.2.2.2.1
      have ne := t.1
      rw [eq,hd,de,flip] at ne
      contradiction
    · exact g

open One.History



theorem performance_iff (f p b a) (h : Listed f b a) :
    linked .performance f p = true ↔
    ∃ d, (d = f.book.first ∨ d = f.book.second) ∧ BoundTo p d ∧
      ∃ x, RestoredAll.Given (ReturnLog.file (localBook f)) x ∧
        Qualifies d x ∧ b = Gain.restore x := by
  have obj := ((listed_iff ..).mp h).2.2
  obtain ⟨e,_,x,g,u,eq,_⟩ := (owed_iff ..).mp h
  rw [link_iff,Link]
  constructor
  · exact fun k => ⟨_,.inl rfl,k,x,g,u,eq⟩
  · rintro ⟨d,hb,k,y,_,q,z⟩
    rcases hb with rfl|rfl
    · exact k
    · obtain ⟨_,_,_,_,_,_,_,_,money,_⟩ := e
      have bad : f.book.second.object = b.object := by
        rw [z]
        exact q.2.2.1.2.2.2.1
      rw [obj,money] at bad
      contradiction

end Dogma.ReturnAnchor
