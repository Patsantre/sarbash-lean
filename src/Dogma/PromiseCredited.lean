import Dogma.PromisePaidSame



set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Settled.Credit
open Promise Transfer Transfer.Single Secondary.Means

structure Effect where
  title : Transfer.Result
  excess : Nat
  deriving Repr, DecidableEq

def portion (e : Item Delivery) (n : Nat) :=
  {e with what:={e.what with units:=min n e.what.units}}

def account (c : Cover) (k : Packet) (d : Replacement.Attributes) (e : Item Delivery) (n : Nat) (u : Suit) :=
  fund c k.debt d e (after k (portion e n) u)

def resolve (c : Cover) (k : Packet) (d : Replacement.Attributes) (t : Moment)
    (e : Item Delivery) (n : Nat) :=
  (recover c k.debt k.cut).bind fun u =>
    if confirmed c k d t (portion e n) n u then
      (result (account c k d e n u) t).map (fun z => Effect.mk z (e.what.units-n))
    else none

theorem correct (c k d t e n z) : resolve c k d t e n=some z ↔
    ∃ u, recover c k.debt k.cut=some u ∧ confirmed c k d t (portion e n) n u=true ∧
      (permitted (account c k d e n u) ∧
       (Cession.change (account c k d e n u).primary (Transfer.entry (account c k d e n u)) t true).map
          Comparison.effect=some z.title) ∧ z.excess=e.what.units-n := by
  cases z
  simp only [resolve,Option.bind_eq_some,←together]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  cases h : confirmed c k d t (portion e n) n u <;>
    simp [h,Option.map_eq_some',eq_comm (a:=e.what.units-n)]
  exact ⟨by rintro ⟨a,q,rfl,v⟩; exact ⟨q,v⟩,fun p => ⟨_,p.1,rfl,p.2⟩⟩

theorem original (c k d e n u) :
    Single.original (account c k d e n u).paid=e := rfl

theorem precise (c k d t e n z) (h : resolve c k d t e n=some z) :
    e.what.forKey=c.guaranty.id ∧ e.what.forKey≠k.debt.principal.key ∧
    e.what.giver=c.guaranty.surety ∧ e.what.recipient=k.debt.principal.creditor ∧
    z.title.successor.units=min n e.what.units ∧
    z.title.held+z.title.successor.units=k.debt.due ∧
    z.title.successor.units+z.excess=e.what.units ∧ z.title.date=e.time ∧ z.title.terms=d ∧
    z.title.successor={k.debt.principal with creditor:=c.guaranty.surety,units:=min n e.what.units} := by
  obtain ⟨u,q,g,b,extra⟩ := (correct ..).mp h
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp q
  have r := (together ..).mpr b
  obtain ⟨_,_,_,_,terms,date,payment,s,_⟩ := extent _ _ _ r
  have instrument := (fixedInstrument _ _ _ r).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,addr,_⟩,_⟩ := ((title ..).mp r).1
  simp only [confirmed,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc,portion] at g
  obtain ⟨_,dif,_,_,v,_,paid,_,le⟩ := g
  simp only [Tape.valid,Tape.addressed,Single.post,Bool.and_eq_true,Bond.direct,beq_iff_eq] at v
  have p : e.what.forKey=c.guaranty.id := v.2.1.1.1.1.2
  have giver : e.what.giver=c.guaranty.surety := v.2.1.1.1.2
  change z.title.successor.units=k.debt.due-(k.debt.due-min n e.what.units) at payment
  have amount : k.debt.due-(k.debt.due-min n e.what.units)=min n e.what.units := by omega
  simp only [account,fund,Single.record,after,portion,amount] at instrument
  exact ⟨p,by rw [p];exact dif,giver,addr,payment.trans amount,s,by omega,date,terms,instrument⟩

theorem underLimit (c k d t e n z) (w : e.what.units≤n) :
    resolve c k d t e n=some z ↔ collect c k d t e n=some z.title ∧ z.excess=0 := by
  have eq : portion e n=e := by simp [portion,Nat.min_eq_right w]
  rw [correct]
  simp only [account,eq,←together,Nat.sub_eq_zero_of_le w,←title]
  rw [evidence]
  simp only [title,←exists_and_right,and_assoc]
end Dogma.Personal.Routes.Choice.Settled.Credit
