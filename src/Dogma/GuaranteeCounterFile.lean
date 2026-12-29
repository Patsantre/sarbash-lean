import Dogma.GuaranteeCounter
set_option autoImplicit false
namespace Dogma.Guarantee.Autonomy.Counter
open Offset (Bal Consumed close)
open Offset.Hearing (threshold Test threshold_iff)
def pair (x : File) (s : Cession.Share) : Offset.Hearing.File :=
  let g := x.edition.text
  let b : Bond := ⟨g.id,g.id,g.secured,.guarantee,g.parties.guarantor,
    g.parties.named,.doAct,.money x.currency,x.before⟩
  {d:=⟨{b:=b,term:=.on x.due},{b:=s.acquired.b,term:=.on s.acquired.terms.due},x.notice,none⟩,
   bornActive:=s.atDate,bornPassive:=g.issued}

def moment (x : File) := x.notice.what.received.getD x.notice.time
def stop (v : Read) (x : File) := veto v (authority x (moment x))

def entryAt (x : File) (cut : Moment) : Option Cession.Share :=
  if fitsFile x && x.notice.time.through cut then
    Cession.change x.own (entry x) x.notice.time x.permitted
  else none
theorem entry_iff (x cut s) : entryAt x cut=some s ↔
    fitsFile x=true ∧ x.notice.time.through cut=true ∧
      Cession.Change x.own (entry x) x.notice.time x.permitted s := by
  unfold entryAt
  split <;> simp_all [←Cession.change_iff]

theorem direction (x t s) (h : entryAt x t=some s) :
    s.acquired.b.creditor=x.edition.text.parties.guarantor ∧
    s.acquired.b.debtor=x.edition.text.parties.named ∧
    x.own.b.creditor=x.edition.text.parties.principal ∧
    s.acquired.b.units+s.prior.b.units=x.own.b.units ∧ s.acquired.terms=x.own.terms := by
  obtain ⟨g,_,m⟩ := (entry_iff ..).mp h
  obtain ⟨_,a,b,c,_⟩ := (fitsFile_iff ..).mp g
  obtain ⟨_,_,l,_,_,_,_,_,k⟩ := m
  obtain ⟨u,d,_,e,j,_⟩ := Cession.remains _ _ _ _ k (Cession.ceiling ..)
  exact ⟨e.trans b,d.trans (l.2.2.1.trans c),l.2.2.2.1.trans a,u,j⟩

def balance (x : File) (s : Cession.Share) : Bal := ⟨x.before,s.acquired.b.units,0,0⟩
def clear (v : Read) (x : File) (cut : Moment) (s : Cession.Share) :=
  !stop v x && threshold {} (pair x s) cut true
def settled (v : Read) (x : File) (cut : Moment) (s : Cession.Share) :=
  if clear v x cut s then close (balance x s) x.notice.what.amount else some (balance x s)
def result (v : Read) (x : File) (cut : Moment) :=
  (entryAt x cut).bind (settled v x cut)

theorem settled_iff (v x cut s z) : settled v x cut s=some z ↔
    (stop v x=false ∧ Test {} (pair x s) cut true ∧
      Consumed (balance x s) z x.notice.what.amount) ∨
    ((stop v x=true ∨ ¬Test {} (pair x s) cut true) ∧ z=balance x s) := by
  unfold settled clear
  cases stop v x <;> cases b : threshold {} (pair x s) cut true <;>
    simp [←threshold_iff,b,Offset.consume_iff] <;> exact eq_comm

theorem outcome (v x t z) : result v x t=some z ↔
    ∃ s, entryAt x t=some s ∧ settled v x t s=some z := by
  unfold result
  cases entryAt x t <;> simp

theorem authorized (v x t z) (h : result v x t=some z) (k : 0<z.net) :
    stop v x=false ∧ z.cash=0 ∧ z.left+z.net=x.before ∧
      ∃ s, entryAt x t=some s ∧ Test {} (pair x s) t true ∧
        z.counter+z.net+s.prior.b.units=x.own.b.units := by
  obtain ⟨s,e,f⟩ := (outcome ..).mp h
  rcases (settled_iff ..).mp f with ⟨g,p,n,_,_,a,b,c,d,_⟩|⟨_,rfl⟩
  · simp [balance] at a b c d
    have u := (direction x t s e).2.2.2.1
    exact ⟨g,c,by omega,s,e,p,by omega⟩
  · simp [balance] at k
end Dogma.Guarantee.Autonomy.Counter
