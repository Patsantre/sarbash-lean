import Dogma.InstalmentDays
import Dogma.GroundsRelease
import Dogma.ForfeitFile
set_option autoImplicit false
namespace Dogma.Redress.Release.Penalty
open Nature (Suit alive)
open Forfeit




structure Clause where
  suit : Suit
  key : Key
  named : Key
  terms : Substitute.Terms
  paper : Key
  cash : Item Delivery
  reached : Bool
  currency : Key

def episode (x : Clause) : Substitute.Episode :=
  ⟨x.terms,x.paper,x.cash,x.reached,none⟩



def sanction (h : History) (x : Clause) := Forfeit.debt h.title x.key x.terms.count

def days (h : History) (n : Nat) :=
  (List.range n).all fun i => (h.day (h.start+i)).file.breach.debt==h.title.obligation

def complete (h : History) (n : Nat) (x : Clause) :=
  h.start==x.suit.due.day+1 && h.start+n==h.observe.day+1 && decide (0<n) &&
  (x.cash.time.day==h.observe.day || x.cash.time.day==h.observe.day+1) && days h n

def Period (h : History) (n : Nat) (x : Clause) :=
  h.start=x.suit.due.day+1 ∧ h.start+n=h.observe.day+1 ∧ 0<n ∧
  (x.cash.time.day=h.observe.day ∨ x.cash.time.day=h.observe.day+1) ∧
  ∀ d, x.suit.due.day<d → d≤h.observe.day → (h.day d).file.breach.debt=h.title.obligation

theorem period (h n x) : complete h n x=true ↔ Period h n x := by
  simp only [complete,Period,days,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.all_eq_true,Overdue.Parts.range,and_assoc]
  constructor
  · rintro ⟨a,b,m,p,w⟩
    refine ⟨a,b,m,p,?_⟩
    intro d l r
    have q := w (d-h.start) (by omega)
    rwa [Nat.add_sub_of_le (by omega : h.start≤d)] at q
  · rintro ⟨a,b,m,p,w⟩
    exact ⟨a,b,m,p,fun i j => w _ (by omega) (by omega)⟩

def receipt (h : History) (w : Choice) (n : Nat) (x : Clause) (t : Moment) :=
  settlement h w n x.key t (if x.reached then [x.cash] else [])

def holds (h : History) (x : Clause) :=
  h.title.obligation==x.suit.obligation && h.title.cause==Trigger.delay &&
  x.suit.due.earlier ⟨h.start,0⟩ && x.named==x.key && x.key != x.suit.obligation.key &&
  x.cash.what.forKey==x.key && h.observe.earlier x.cash.time &&
  h.title.countervalue==Object.money x.currency && !x.terms.title

def Bound (h : History) (x : Clause) :=
  h.title.obligation=x.suit.obligation ∧ h.title.cause=.delay ∧
  x.suit.due.earlier ⟨h.start,0⟩=true ∧ x.named=x.key ∧ x.key≠x.suit.obligation.key ∧
  x.cash.what.forKey=x.key ∧ h.observe.earlier x.cash.time=true ∧
  h.title.countervalue=.money x.currency ∧ x.terms.title=false

theorem holds_iff (h x) : holds h x=true ↔ Bound h x := by simp [holds,Bound,and_assoc]

def instead (h : History) (x : Clause) (t : Moment) :=
  x.terms.intent==Substitute.Purpose.substitute && x.terms.asset==Object.money x.currency &&
    Substitute.assent x.suit.obligation x.terms t &&
    Substitute.given (sanction h x) (episode x) t &&
    alive x.suit x.terms.atTime && alive x.suit x.cash.time

def closes (h : History) (w : Choice) (n : Nat) (x : Clause) (t : Moment) :=
  holds h x && complete h n x && instead h x t &&
  receipt h w n x t==some (Account.mk x.terms.count 0 0)

theorem exact (h w n x t) :
    closes h w n x t=true ↔ Bound h x ∧ Period h n x ∧
      (x.terms.intent=.substitute ∧ x.terms.asset=.money x.currency ∧
      Substitute.Mutual x.suit.obligation x.terms t ∧
      Substitute.Given (sanction h x) (episode x) t) ∧
      alive x.suit x.terms.atTime=true ∧ alive x.suit x.cash.time=true ∧
      receipt h w n x t=some ⟨x.terms.count,0,0⟩ := by
  simp [closes,instead,holds_iff,period,Substitute.mutual_iff,Substitute.given_iff,and_assoc]

theorem noCashCredit (h w n x t) (p : closes h w n x t=true) :
    Received x.suit.obligation t [x.cash] 0 ∧
    (episode x).sending=x.cash ∧ x.cash.what.forKey=x.key ∧ x.key≠x.suit.obligation.key := by
  obtain ⟨_,_,_,_,ne,actual,_⟩ := ((exact ..).mp p).1
  exact ⟨Received.omitEvent .start (fun q => ne (actual.symm.trans q.2.2.1)),rfl,actual,ne⟩



theorem release (h w n x t) (p : closes h w n x t=true) :
    let projected : Substitute.Episode := {episode x with
      sending:={x.cash with what:={x.cash.what with forKey:=x.suit.obligation.key}}}
    ceased .either x.suit t none (some projected)=true := by
  intro y
  obtain ⟨⟨same,_,_,_,_,_,_,_,no⟩,_,⟨i,a,m,g⟩,f,r,_⟩ := (exact ..).mp p
  apply (each ..).mpr
  refine .inr ⟨y,rfl,x.currency,(inLieu_iff ..).mpr
    ⟨(alternative_iff ..).mpr ⟨i,a,m,?_⟩,f,r,Or.inl no⟩⟩
  simp [Substitute.Given,Substitute.Vested,y,episode,sanction,Forfeit.debt,same,no] at g ⊢
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.2⟩

theorem assessed (h w n x t) (p : closes h w n x t=true) :
    bill h w n=some (10000*x.terms.count) := by
  obtain ⟨_,_,⟨_,_,_,_⟩,_,_,receiptOk⟩ := (exact ..).mp p
  unfold receipt at receiptOk
  obtain ⟨val,amount,_,whole,_,_,paidUp⟩ := (Forfeit.paid ..).mp receiptOk
  obtain ⟨_,_,bal⟩ := (balance_iff ..).mp paidUp
  have size : x.terms.count+0=val/10000 := bal.1
  have total := Nat.mod_add_div val 10000
  rw [whole,Nat.zero_add,← size,Nat.add_zero] at total
  rw [total,amount]

end Dogma.Redress.Release.Penalty
