import Dogma.EarnestHearing



set_option autoImplicit false
namespace Dogma.Earnest.Paper
open Hearing (File Voice Use)

structure Wording where
  id : Key
  contract : Key
  payer : Person
  recipient : Person
  size : Nat
  kind : Intent
  deriving DecidableEq

structure Sign where
  terms : Wording
  party : Person
  empowered : Bool
  known : Moment

structure Folder where
  sale : Sale
  payment : Payment
  words : Wording
  marks : List Sign
  other : Option Exhibit
  invokes : Person
  voices : List Voice

def needs (w : Wording) := w.kind==.earnest && writingRequired w.size
theorem mandatory (w) : needs w=true ↔ w.kind=.earnest ∧ 0<w.size := by
  simp [needs,writingRequired]
theorem allSizes (w : Wording) (h : w.kind=.earnest) (n m : Nat)
    (a : 0<n) (b : 0<m) :
    needs {w with size:=n}=true ∧ needs {w with size:=m}=true := by
  exact ⟨(mandatory ..).mpr ⟨h,a⟩,(mandatory ..).mpr ⟨h,b⟩⟩

def signed (x : Folder) (t : Moment) (p : Person) :=
  x.marks.any fun a => a.terms==x.words && a.party==p && a.empowered && a.known.through t
def Signed (x : Folder) (t : Moment) (p : Person) :=
  ∃ a ∈ x.marks, a.terms=x.words ∧ a.party=p ∧ a.empowered=true ∧ a.known.through t=true
theorem signature (x t p) : signed x t p=true ↔ Signed x t p := by
  simp [signed,Signed,List.any_eq_true,and_assoc]

def instrument (x : Folder) (t : Moment) :=
  x.words.contract==x.sale.id && x.words.payer==x.sale.buyer && x.words.recipient==x.sale.seller &&
  x.sale.buyer != x.sale.seller && decide (0<x.words.size) &&
  signed x t x.sale.buyer && signed x t x.sale.seller

def Joint (x : Folder) (t : Moment) :=
  x.words.contract=x.sale.id ∧ x.words.payer=x.sale.buyer ∧ x.words.recipient=x.sale.seller ∧
  x.sale.buyer≠x.sale.seller ∧ 0<x.words.size ∧
  Signed x t x.sale.buyer ∧ Signed x t x.sale.seller

theorem same (x t) : instrument x t=true ↔ Joint x t := by
  simp [instrument,Joint,signature,and_assoc]

def file (x : Folder) (t : Moment) : File :=
  let matching := instrument x t && x.words.size==x.payment.sum
  let page := if matching then some (Exhibit.mk x.sale.id t x.words.kind .agreedText) else none
  ⟨x.sale,x.payment,⟨page,x.other⟩,x.invokes,x.voices⟩

theorem identifies (x t) :
    earnestWriting x.sale t {(file x t).material with conclusion:=none}=true ↔
    Joint x t ∧ x.words.size=x.payment.sum ∧ x.words.kind=.earnest := by
  have h : t.through t=true := by simp [Moment.through]
  simp only [file]
  split <;> simp_all [earnestWriting,Option.any,explicit,available,same,and_assoc]
  all_goals simp_all [eq_comm]

def ruling (x : Folder) (t seen : Moment) :=
  Hearing.find .usual (file x seen) t seen

theorem earnest (x t d) :
    ruling x t d=some .earnest ↔
    Hearing.openCase .usual (file x d) t d=true ∧
    0<amount x.sale x.payment t ∧ amount x.sale x.payment t≤x.sale.price ∧
    Hearing.states (file x d) d x.sale.buyer true=true ∧
    Hearing.states (file x d) d x.sale.seller true=true ∧
    readAs x.sale d (file x d).material=.earnest := by
  rw [ruling,Hearing.proved]
  simp [Hearing.reading,file]

theorem advance (x t d) : ruling x t d=some .advance ↔
    Hearing.openCase .usual (file x d) t d=true ∧
    0<amount x.sale x.payment t ∧ amount x.sale x.payment t≤x.sale.price ∧
    (Hearing.free (file x d) d=false ∨ readAs x.sale d (file x d).material≠.earnest) := by
  rw [ruling,Hearing.presumed]
  simp [Hearing.reading,file]

theorem witness (x : Folder) (t d a) (k : Exhibit.how a=.witnesses) :
    ruling {x with other:=some a} t d=ruling {x with other:=none} t d := by
  simp [ruling,Hearing.find,Hearing.openCase,Hearing.free,Hearing.pressure,Hearing.states,
    Hearing.contrary,Hearing.original,Hearing.reading,file,silent _ _ _ a k,instrument,signed]
end Dogma.Earnest.Paper
