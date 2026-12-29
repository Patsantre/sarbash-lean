import Dogma.NoticeSurplusTransfer
import Dogma.Promise




set_option autoImplicit false

namespace Dogma.Personal.Alert.Portion
open Arrangement Arrangement.Source Arrangement.Source.Surplus
open Transfer.SuretyOutcome
open Secondary.Warning (DeliveryRecord Proper)
open Secondary.Triangle (Money)



structure Filing where
  call : Item Promise.Suit
  suit : Option (Item Promise.Suit)
  deriving Repr, DecidableEq

def filing (c : Cover) (f : File) : Filing :=
  let body : Promise.Suit :=
    ⟨c.original.creditor,c.i.surety,c.i.id,c.original.key,c.original.object,f.p.amount⟩
  ⟨⟨f.p.callId,c.original.deal,f.p.called,body⟩,
    f.p.suit.map fun u => ⟨u.1,c.original.deal,u.2,body⟩⟩

def Presented (c : Cover) (f : File) (x : Filing) :=
  x.call.uid = f.p.callId ∧ x.call.deal = c.original.deal ∧ x.call.time = f.p.called ∧
  x.call.what.k = c.original.creditor ∧ x.call.what.p = c.i.surety ∧
  x.call.what.instrument = c.i.id ∧ x.call.what.principal = c.original.key ∧
  x.call.what.asset = c.original.object ∧ x.call.what.qty = f.p.amount ∧
  x.suit = f.p.suit.map fun u => ⟨u.1,c.original.deal,u.2,x.call.what⟩

theorem filing_iff (c f x) : x = filing c f ↔ Presented c f x := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rcases x with ⟨⟨i,m,t,⟨k,p,r,b,o,n⟩⟩,s⟩
    simp only [Presented]
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

def inquire (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence)
    (f : File) (x : Filing) (w : Basis) (v : View) : Option Brief :=
  if x = filing c f then ask c birth ps ok f w v else none

theorem inquire_iff (c birth ps ok f x w v b) :
    inquire c birth ps ok f x w v = some b ↔
    Presented c f x ∧ Facts c birth ps ok f ∧ b = brief c ps f w v := by
  by_cases h : x = filing c f <;> simp [inquire,← filing_iff,h,ask_iff]



def Delivered (c : Cover) (f : File) (e : DeliveryRecord) (i : Key) (t : Moment) :=
  c.original.deal = e.deal ∧ e.what.fromParty = c.i.surety ∧
  e.what.toParty = c.original.debtor ∧ e.what.forId = i ∧
  t.earlier e.time = true ∧ e.time.earlier f.stop = true

def Letter (c : Cover) (f : File) :=
  ∃ e ∈ f.letters, Delivered c f e f.p.callId f.p.called

def InCourt (c : Cover) (f : File) :=
  ∃ i t, f.p.suit = some (i,t) ∧
    ∃ e, (e ∈ f.letters ∨ e ∈ f.joined) ∧ Delivered c f e i t

def Trigger (c : Cover) (f : File) (w : Basis) :=
  (w = .claim ∧ Letter c f) ∨ InCourt c f

theorem trigger_iff {c birth ps ok f} (h : Facts c birth ps ok f) (w) :
    Served w f ↔ Trigger c f w := by
  obtain ⟨_,_,_,_,_,_,debt,party,_⟩ := h.names
  simp only [Served,Proper,debt,party,Trigger,Letter,InCourt,Delivered]

theorem channels {c birth ps ok f} (h : Facts c birth ps ok f) :
    (Served .claim f ↔ Letter c f ∨ InCourt c f) ∧
    (Served .lawsuit f ↔ InCourt c f) ∧
    (Omission.Absent f ↔ ¬ Letter c f ∧ ¬ InCourt c f) := by
  simp [absent,trigger_iff h,Trigger,not_or]

theorem duty_iff (c birth ps ok f x w v d) :
    (∃ b, inquire c birth ps ok f x w v = some b ∧ d ∈ b.instruction.mustTell) ↔
    Presented c f x ∧ Facts c birth ps ok f ∧ Trigger c f w ∧ Available f d := by
  by_cases e : x = filing c f
  · simp only [inquire,e,if_true,Surplus.duty_iff,← filing_iff,true_and]
    exact and_congr_right fun h => and_congr (trigger_iff h w) Iff.rfl
  · simp [inquire,← filing_iff,e]

theorem timing {c birth ps ok f x w v b} (h : inquire c birth ps ok f x w v = some b) :
    c.terms.due.through x.call.time = true ∧ x.call.time.earlier f.stop = true ∧
    x.call.what.k = c.i.creditor ∧ x.call.what.p = c.i.surety ∧
    c.original.debtor = c.i.debtor ∧ b.canInform = true ∧
    (b.canJoin = true ↔ ∃ i t, f.p.suit = some (i,t) ∧
      x.call.time.through t = true ∧ t.earlier f.stop = true) ∧
    (b.notified = true ↔ Trigger c f w) ∧
    Measured c (strictPart ps f) f b.prior ∧ Measured c ps f b.inclusive := by
  obtain ⟨x0,r,e⟩ := (inquire_iff ..).mp h
  rw [(filing_iff ..).mpr x0]
  obtain ⟨_,_,_,sel,_,_,_,_,_,_,_,_,_,due,_⟩ := r.names
  have who := (selected ..).mp sel
  have a := (ask_iff c birth ps ok f w v b).mpr ⟨r,e⟩
  obtain ⟨i,j,n⟩ := notified a
  exact ⟨due,r.called,who.2.1,rfl,who.1,i,j,n.trans (trigger_iff r w),(sums a).1,(sums a).2.1⟩



def Relevant (f : File) (v : View) (g : Paper) :=
  g ∈ f.proof ∧
  match v with
  | .byRequest => g.forClaim = true ∧ g.available.earlier f.stop = true ∧
      ((g.reason = f.p.callId ∧ f.p.called.earlier f.stop = true) ∨
       ∃ t, f.p.suit = some (g.reason,t) ∧ f.p.called.through t = true ∧
         t.earlier f.stop = true)
  | .byDefect _ => ∃ e, Available f e ∧
      g.reason = e.id ∧ g.available.earlier f.stop = true ∧ g.forDefence = true

def Untold (f : File) (d : Defect) :=
  Available f d ∧ ¬ Reply f d.available d.id f.told

def Withheld (f : File) (v : View) (g : Paper) :=
  Relevant f v g ∧ ¬ Reply f g.available g.id f.sent



def Shortfall (f : File) (v : View) (d : Defect) : Prop :=
  match v with
  | .byDefect .each => Untold f d ∨ ∃ g, Withheld f v g ∧ g.reason = d.id
  | _ => (∃ g, Withheld f v g) ∨ ∃ e, Untold f e

theorem papers_iff {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (g) :
    g ∈ b.instruction.mustSend ↔ Served w f ∧ Relevant f v g := by
  have need := Surplus.duty h
  rw [((ask_iff ..).mp h).2] at need ⊢
  change g ∈ sheets w v (atPayment f) ↔ _
  change ∀ d, d ∈ needs w (atPayment f) ↔ _ at need
  cases v with
  | byRequest =>
    simp only [sheets,List.mem_filter,Demand.owes_iff,activeSuit,Relevant]
    rw [← service w f]
    constructor
    · rintro ⟨_,s,m,k,t,e⟩
      exact ⟨s,m,k,t,e.imp_right fun ⟨u,⟨g,_⟩,a,b⟩ => ⟨u,g,a,b⟩⟩
    · rintro ⟨s,m,k,t,e⟩
      exact ⟨m,s,m,k,t,e.imp_right fun ⟨u,g,a,b⟩ => ⟨u,⟨g,b⟩,a,b⟩⟩
  | byDefect r =>
    simp only [sheets,List.mem_filter,List.any_eq_true,need,needed,Bool.and_eq_true,
      beq_iff_eq,Relevant,and_assoc,exists_and_left]
    exact and_left_comm

theorem withheld_iff {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (g) :
    g ∈ b.instruction.notSent ↔ Served w f ∧ Withheld f v g := by
  have p := papers_iff h g
  rw [((ask_iff ..).mp h).2] at p ⊢
  change g ∈ (sheets w v (atPayment f)).filter
    (fun z => !(returned (atPayment f) z.available z.id f.sent)) ↔ _
  change g ∈ sheets w v (atPayment f) ↔ _ at p
  rw [List.mem_filter,p,Bool.not_eq_true',Withheld,← replied,← ne_eq,← Bool.eq_false_iff]
  exact and_assoc

theorem shortfall_iff {c birth ps ok f w v b} (h : ask c birth ps ok f w v = some b) (d) :
    Gap v b.instruction d ↔ Served w f ∧ Shortfall f v d := by
  have told (e) : e ∈ b.instruction.notTold ↔ Served w f ∧ Untold f e := Surplus.omission h e
  have docs := withheld_iff h
  cases v with
  | byDefect r =>
    cases r <;> simp only [Gap,Shortfall,told,docs,and_assoc,exists_and_left,and_or_left]
  | byRequest => simp only [Gap,Shortfall,told,docs,exists_and_left,and_or_left]

end Dogma.Personal.Alert.Portion
