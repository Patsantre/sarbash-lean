import Dogma.Origins
import Dogma.Performance




set_option autoImplicit false
namespace Dogma.Sale
open Origin

structure Terms where
  deal : Deal
  origin : Key
  concluded : Moment
  seller : Person
  buyer : Person
  thing : Nat
  currency : Nat
  price : Nat
  articleKey : Key
  priceKey : Key
  deriving Repr, DecidableEq

def transfer (s : Terms) : Bond :=
  ⟨s.articleKey,s.deal,s.origin,.agreement,s.seller,s.buyer,.doAct,.thing s.thing,1⟩
def fee (s : Terms) : Bond :=
  ⟨s.priceKey,s.deal,s.origin,.agreement,s.buyer,s.seller,.doAct,.money s.currency,s.price⟩

theorem reciprocal (s : Terms) :
    (transfer s).matches ⟨s.buyer,s.seller,.doAct,.thing s.thing,1⟩ = true ∧
    (fee s).matches ⟨s.seller,s.buyer,.doAct,.money s.currency,s.price⟩ = true := by
  simp [exact_request,transfer,fee,Bond.answer]

theorem no_double_use (s : Terms) (e : Item Delivery) :
    ¬ ((transfer s).direct e = true ∧ (fee s).direct e = true) := by
  rintro ⟨h,g⟩
  have x := ((direct_iff _ _).mp h).2.2.1.2.2.2.1
  have y := ((direct_iff _ _).mp g).2.2.1.2.2.2.1
  have z := x.trans y.symm
  cases z

structure DealFile where
  terms : Terms
  signatures : Assembly
  events : List (Item Delivery)
  atTime : Moment
  deriving Repr, DecidableEq

def admitted (d : DealFile) : Bool :=
  let s := d.terms
  concord d.signatures && d.signatures.first == s.seller && d.signatures.second == s.buyer &&
  s.articleKey != s.priceKey && decide (0 < s.price) &&
  s.concluded.through d.atTime && Trace.ordered d.events &&
  d.events.all (fun e => e.deal != s.deal ||
    (s.concluded.earlier e.time && e.uid != s.origin))

def InScope (d : DealFile) : Prop :=
  let s := d.terms
  Agreed d.signatures ∧ d.signatures.first = s.seller ∧ d.signatures.second = s.buyer ∧
  s.articleKey ≠ s.priceKey ∧ 0 < s.price ∧ s.concluded.through d.atTime = true ∧
  Trace.Admissible d.events ∧ ∀ e ∈ d.events, e.deal = s.deal →
    s.concluded.earlier e.time = true ∧ e.uid ≠ s.origin

theorem admission (d : DealFile) : admitted d = true ↔ InScope d := by
  simp [admitted,InScope,concord_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]
  intro _ _ _ _ _ _ _
  exact forall_congr' fun e => forall_congr' fun _ => by
    by_cases h : e.deal = d.terms.deal <;> simp [h]

structure Report where
  article : Account
  payment : Account
  owner : Person
  sellerAcquires : Nat
  deriving Repr, DecidableEq

def run (d : DealFile) : Option Report :=
  if admitted d then
    let s := d.terms
    let g := balance (transfer s) d.atTime d.events
    let p := balance (fee s) d.atTime d.events
    some ⟨g,p,if g.openAmount == 0 then s.buyer else s.seller,p.credited⟩
  else none


def Result (d : DealFile) (r : Report) : Prop :=
  let s := d.terms
  InScope d ∧ ∃ x y,
    Received (transfer s) d.atTime d.events x ∧
    Received (fee s) d.atTime d.events y ∧
    Balances 1 x r.article ∧ Balances s.price y r.payment ∧
    (r.article.openAmount = 0 → r.owner = s.buyer) ∧
    (r.article.openAmount ≠ 0 → r.owner = s.seller) ∧
    r.sellerAcquires = r.payment.credited

theorem sale_iff (d : DealFile) (r : Report) : run d = some r ↔ Result d r := by
  have mov : (transfer d.terms).units = 1 := rfl
  have cash : (fee d.terms).units = d.terms.price := rfl
  constructor
  · intro h
    unfold run at h
    split at h
    · next ok =>
      cases h
      obtain ⟨x,g,bg⟩ := (balance_iff (transfer d.terms) d.atTime d.events _).mp rfl
      obtain ⟨y,p,bp⟩ := (balance_iff (fee d.terms) d.atTime d.events _).mp rfl
      exact ⟨(admission d).mp ok,x,y,g,p,bg,bp,by simp_all,by simp_all,rfl⟩
    · cases h
  · rintro ⟨ok,x,y,g,p,bg,bp,z,nz,cashEq⟩
    rw [← mov] at bg
    rw [← cash] at bp
    have t := (balance_iff _ _ _ _).mpr ⟨x,g,bg⟩
    have f := (balance_iff _ _ _ _).mpr ⟨y,p,bp⟩
    simp only [run,if_pos ((admission d).mpr ok),t,f,Option.some.injEq]
    cases r
    simp only [Report.mk.injEq] at *
    rename_i article payment owner proceeds
    by_cases zero : article.openAmount = 0
    · simp_all
    · simp_all

def terms : Terms := ⟨7,1,⟨1,1⟩,10,20,6,1,5,3,8⟩
def give : Item Delivery := ⟨2,7,⟨2,1⟩,⟨3,10,20,.thing 6,1⟩⟩
def pay : Item Delivery := ⟨3,7,⟨2,2⟩,⟨8,20,10,.money 1,5⟩⟩
def exampleFile (es : List (Item Delivery)) : DealFile := ⟨terms,both,es,⟨2,2⟩⟩

theorem phases :
    run (exampleFile []) = some ⟨⟨0,1,0⟩,⟨0,5,0⟩,10,0⟩ ∧
    run (exampleFile [give]) = some ⟨⟨1,0,0⟩,⟨0,5,0⟩,20,0⟩ ∧
    run (exampleFile [pay]) = some ⟨⟨0,1,0⟩,⟨5,0,0⟩,10,5⟩ ∧
    run (exampleFile [give,pay]) = some ⟨⟨1,0,0⟩,⟨5,0,0⟩,20,5⟩ ∧
    run (exampleFile [give,{pay with what := {pay.what with recipient := 11}}]) =
      some ⟨⟨1,0,0⟩,⟨0,5,0⟩,20,0⟩ ∧
    run (exampleFile [{give with time := ⟨1,1⟩}]) = none ∧
    run (exampleFile [give,give]) = none ∧
    run {exampleFile [give,pay] with atTime := ⟨2,1⟩} = run (exampleFile [give]) := by decide

end Dogma.Sale
