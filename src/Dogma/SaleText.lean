import Dogma.SpecificAuthority
import Dogma.Reciprocal
set_option autoImplicit false
namespace Dogma.Sale.Signed
open Origin



structure Draft where
  number : Nat
  content : Terms
  deriving Repr, DecidableEq

def selecting (m : Assembly) (xs : List Draft) := xs.filter fun x => x.number==m.draft
def per (d : Draft) (side : Terms → Bond) : Specific.Proposal :=
  ⟨d.number,none,.create (side d.content)⟩

def read (xs : List Draft) (d : DealFile) : Option Report :=
  if selecting d.signatures xs=[⟨d.signatures.draft,d.terms⟩] then run d else none

theorem read_iff (xs d r) : read xs d=some r ↔
    selecting d.signatures xs=[⟨d.signatures.draft,d.terms⟩] ∧ Result d r := by
  simp only [read,←sale_iff]
  split <;> simp_all

theorem oneRecord {xs d r d' r'} (a : read xs d=some r) (b : read xs d'=some r')
    (id : d.signatures.draft=d'.signatures.draft) : d.terms=d'.terms := by
  have q := ((read_iff ..).mp a).1
  have k := ((read_iff ..).mp b).1
  simp only [selecting,id] at q k
  have same := q.symm.trans k
  simpa using same

theorem formed {xs d r} (h : read xs d=some r) :
    Agreed d.signatures ∧ d.terms.seller≠d.terms.buyer ∧
    d.terms.articleKey≠d.terms.priceKey ∧ 0<d.terms.price ∧
    d.terms.seller ∈ d.signatures.people ∧ d.terms.buyer ∈ d.signatures.people := by
  obtain ⟨_,⟨⟨g,s,b,n,p,_⟩,_⟩⟩ := (read_iff ..).mp h
  exact ⟨g,by rw [←s,←b];exact g.1,n,p,by simp [Assembly.people,s],by simp [Assembly.people,b]⟩

def project (xs : List Draft) (side : Terms → Bond) :=
  xs.map fun x => per x side

theorem chosen (xs m side) :
    ((project xs side).filter fun a => a.version==m.draft)=project (selecting m xs) side := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases g : x.number==m.draft <;>
      simp [project,per,selecting,g] at ih ⊢ <;> exact ih

def creates (m : Assembly) (xs : List Draft) (s : Terms) (side : Terms → Bond) :=
  Specific.meeting m (project xs side) none (.create (side s))=some (.established (side s))

theorem bothDebts {xs d r} (h : read xs d=some r) :
    creates d.signatures xs d.terms transfer ∧ creates d.signatures xs d.terms fee := by
  obtain ⟨g,diff,_,price,s,b⟩ := formed h
  have eq := ((read_iff ..).mp h).1
  constructor
  · apply (Specific.meeting_iff ..).mpr
    rw [chosen,eq]
    exact ⟨rfl,⟨⟨diff,g,s,b⟩,rfl⟩,Nat.zero_lt_succ _,rfl⟩
  apply (Specific.meeting_iff ..).mpr
  rw [chosen,eq]
  exact ⟨rfl,⟨⟨Ne.symm diff,g,b,s⟩,rfl⟩,price,rfl⟩

def counter (s : Terms) (linked : Bool) : Exchange.Pair := ⟨transfer s,fee s,linked⟩

theorem joint {xs d r} (h : read xs d=some r) (v : Bool) :
    Exchange.pair (counter d.terms v)=v ∧
    Bilateral.exchange d.terms.deal d.terms.seller d.terms.buyer (Bilateral.sale d.terms) v=v := by
  obtain ⟨_,diff,n,_⟩ := formed h
  have a := (Bilateral.two_links _ diff).1
  simp [Bilateral.exchange,a,Exchange.pair,counter,transfer,fee,n,diff]

def book := [Draft.mk 1 terms]
def file := exampleFile [give,pay]
def seven := {terms with price:=7}
def current := {both with draft:=2,votes:=[⟨10,2⟩,⟨20,2⟩]}
def other := {file with terms:=seven,signatures:=current}
def withThird := {current with rest:=[30]}
def collision := {terms with priceKey:=3}
theorem wrongText :
    (run {file with terms:=seven}).map (·.payment.openAmount)=some 2 ∧
    read book {file with terms:=seven}=none ∧
    read book {file with terms:={terms with thing:=7}}=none ∧
    read book {file with terms:={terms with concluded:=⟨1,2⟩}}=none ∧
    read book {file with terms:={terms with deal:=8}}=none ∧
    read book {file with terms:={terms with currency:=2}}=none ∧
    read (book++[⟨1,seven⟩]) file=none ∧
    read (book++[⟨1,seven⟩]) {file with terms:=seven}=none ∧
    read (book++[⟨2,seven⟩]) file=run file ∧
    (read (book++[⟨2,seven⟩]) other).map (·.payment.openAmount)=some 2 ∧
    read [⟨2,seven⟩] {other with signatures:=withThird}=none ∧
    read [⟨2,seven⟩] {other with signatures:={withThird with votes:=⟨30,2⟩::current.votes}}=run other := by
  repeat' first | apply And.intro | rfl

theorem bothKeys :
    (read book file).isSome=true ∧
    Bilateral.exchange 7 10 20 (Bilateral.sale collision) true=true ∧
    Exchange.pair (counter collision true)=false ∧
    read [⟨1,collision⟩] {file with terms:=collision}=none ∧
    Exchange.pair (counter terms true)=true ∧
    Exchange.pair (counter terms false)=false := by decide
end Dogma.Sale.Signed
