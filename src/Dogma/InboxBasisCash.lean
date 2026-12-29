import Dogma.InboxBasisPaths
set_option autoImplicit false
set_option maxHeartbeats 8200000
set_option maxRecDepth 20000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)





def paid (e : Life.Event) : Option (Life.Person × Life.Person × Life.Person × Money) :=
  match e.fact with
  | .paid x y u n => some (x,y,u,n)
  | _ => none

def sole (p : Model.Rules) (e : Life.Event) : Option Model.Recourse :=
  match marks p e with
  | [m] => some m
  | _ => none

theorem sole_iff (p e m) : sole p e=some m ↔ marks p e=[m] := by
  unfold sole
  cases marks p e with
  | nil => simp
  | cons b t => cases t <;> simp

theorem paid_iff (e x y u n) : paid e=some (x,y,u,n) ↔ e.fact=.paid x y u n := by
  unfold paid
  cases e.fact <;> simp



def item (a : Model.Answer) (p : Model.Rules) (e : Life.Event) : Option Revision.Payment := do
  let m ← sole p e
  let b ← paid e
  let l ← a.book.lookup m.source
  let d ← paid l.event
  let c ← (candidate a m.source m.path).toOption
  if before l.event e && (m.path==.refund || m.path==.repeatRegress) &&
      c.debtor==b.1 && c.holder==b.2.1 && d.2.2.1==b.2.2.1 then
    some ⟨m.source,m.path,b.2.2.2,c.due⟩
  else none

def Traced (a : Model.Answer) (p : Model.Rules) (e : Life.Event) (r : Revision.Payment) :=
  ∃ (m : Model.Recourse) (x y w : Life.Person) (n : Money) (l : Life.Ledger.Line)
      (x' y' w' : Life.Person) (n' : Money) (c : Claim),
    marks p e=[m] ∧ e.fact=.paid x y w n ∧ a.book.lookup m.source=some l ∧
    l.event.fact=.paid x' y' w' n' ∧ candidate a m.source m.path=.ok c ∧
    before l.event e=true ∧ (m.path=.refund ∨ m.path=.repeatRegress) ∧
    c.debtor=x ∧ c.holder=y ∧ w'=w ∧ r=⟨m.source,m.path,n,c.due⟩

theorem toOption_iff {α ε : Type} (r : Except ε α) (v : α) :
    r.toOption=some v ↔ r=.ok v := by cases r <;> simp [Except.toOption]

theorem item_iff (a p e r) : item a p e=some r ↔ Traced a p e r := by
  simp only [item,bind,Option.bind_eq_some,toOption_iff,sole_iff]
  constructor
  · rintro ⟨m,s,⟨x,y,w,n⟩,b,l,g,⟨x',y',w',n'⟩,d,c,j,f⟩
    split at f
    · next k =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at k
      exact ⟨m,x,y,w,n,l,x',y',w',n',c,
        s,(paid_iff ..).mp b,g,(paid_iff ..).mp d,j,
        k.1.1.1.1,k.1.1.1.2,k.1.1.2,k.1.2,k.2,(Option.some.inj f).symm⟩
    · contradiction
  · rintro ⟨m,x,y,w,n,l,x',y',w',n',c,s,b,g,d,j,t,u,k,h,i,rfl⟩
    refine ⟨m,s,(x,y,w,n),(paid_iff ..).mpr b,l,g,(x',y',w',n'),(paid_iff ..).mpr d,c,j,?_⟩
    simp [t,u,k,h,i,Bool.or_eq_true,beq_iff_eq]

def post (a : Model.Answer) (p : Model.Rules) (b : Accounts)
    (e : Life.Event) : Option Accounts := do
  let r ← item a p e
  (Revision.applyPayment a b r).toOption

def Posted (a p b e g) := ∃ r, Traced a p e r ∧ Revision.applyPayment a b r=.ok g

theorem post_iff (a p b e g) : post a p b e=some g ↔ Posted a p b e g := by
  simp only [Posted,←item_iff,post,bind,Option.bind]
  cases item a p e with
  | none => simp
  | some r => cases v : Revision.applyPayment a b r <;> simp [Except.toOption,v,eq_comm]

def account (a : Model.Answer) (p : Model.Rules) (b : Accounts) : List Life.Event → Option Accounts
  | [] => some b
  | e::es => (post a p b e).bind (fun g => account a p g es)

inductive PostedAll (a : Model.Answer) (p : Model.Rules) :
    Accounts → List Life.Event → Accounts → Prop where
  | nil {b} : PostedAll a p b [] b
  | cons {b c d e es} : Posted a p b e c → PostedAll a p c es d → PostedAll a p b (e::es) d

theorem account_iff (a p b es d) : account a p b es=some d ↔ PostedAll a p b es d := by
  induction es generalizing b with
  | nil =>
    constructor
    · intro h
      cases Option.some.inj h
      exact .nil
    · intro h;cases h;rfl
  | cons e es ih =>
    constructor
    · rw [account]
      cases g : post a p b e with
      | none => simp
      | some c =>
        exact fun h => .cons ((post_iff ..).mp g) ((ih c).mp h)
    · intro h
      cases h with
      | cons j k =>
        rw [account,(post_iff ..).mpr j]
        exact (ih _).mpr k


end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases
