import Dogma.BankNegativeSuit




set_option autoImplicit false
namespace Dogma.Guarantee.BankNegative
open Ceiling.Delay
open Review (Dates Span)
open Call.Trigger (Context Other occurs)
open Overdue.Period.Damage (recover)
open Obligations.IndependentGuarantee (LiabilityLimit)

structure Outside where
  principal : Context
  damage : Other
  lossID : Key



def quantify (e : Option Evidence) (n : Nat) : Option Nat :=
  match e with
  | some .yes => some n
  | some .no => some 0
  | _ => none

def external (b : Book) (o : Outside) :=
  let c := o.principal
  let a := o.damage
  let test := occurs b.x.d.text c (Review.point b.x.request.main.sent) a b.x.request.ground
  (quantify (test .defaulted) (c.debt.units-Call.Trigger.paid c),
   quantify (test (.another o.lossID)) (a.without-a.actual))

theorem external_iff (b o n m) (hn : 0<n) (hm : 0<m) :
    external b o=(some n,some m) ↔
    let g := b.x.d.text
    let t := Review.point b.x.request.main.sent
    let c := o.principal
    let a := o.damage
    Call.Trigger.scope g c=true ∧ g.trigger=b.x.request.ground ∧
      Call.Trigger.missing c t=.yes ∧ c.debt.units-Call.Trigger.paid c=n ∧
      Call.Trigger.harm g c t a o.lossID=.yes ∧ a.without-a.actual=m := by
  have pos (e : Option Evidence) (u k : Nat) (h : 0<k) :
      quantify e u=some k ↔ e=some .yes ∧ u=k := by
    cases e with
    | none => simp [quantify]
    | some i => cases i <;> simp [quantify] <;> omega
  simp only [external,Prod.mk.injEq,pos _ _ n hn,pos _ _ m hm,occurs]
  split <;> simp_all [and_assoc]

structure Terms where
  data : Data
  reach : Ceiling.Reach
  blame : Ceiling.Blame

abbrev Charge := Nat × Option Nat × Option Nat
def zero : Charge := (0,none,some 0)



def basis (b : Book) :=
  {b.x with request:={b.x.request with requested:=quota b}}

theorem sameHistory (b t w d) :
    (episode (basis b) w t d).book.reason.debt.units=quota b ∧
    (episode (basis b) w t d).book.payments=payments b.x t ∧
    Court.sum (episode (basis b) w t d).book.payments=received b.x t :=
  ⟨rfl,rfl,Court.oneSum b.x t⟩



def pricedSeparately (b : Book) :=
  b.peer.isNone || b.x.limit==LiabilityLimit.ordinary

def extra (b : Book) (t : Moment) (s : State) (d : Terms) : Option Charge :=
  if s.delayed then
    if pricedSeparately b then account (basis b) s.period t d.data d.reach d.blame else none
  else some zero

def Calculated (b : Book) (t : Moment) (w : Dates) (d : Terms) (a : Charge) : Prop :=
  let x := basis b
  let z := d.data
  base x w t z=true ∧
    recover .offset (episode x w t z) z.liability z.rates z.scale z.year z.proof =
      some ⟨a.1,a.2.1⟩ ∧ ceiling x d.reach d.blame (a.1+a.2.1.getD 0)=a.2.2

theorem extra_iff (b t s d a) : extra b t s d=some a ↔
    (s.delayed=false ∧ a=zero) ∨
      (s.delayed=true ∧ pricedSeparately b=true ∧ Calculated b t s.period d a) := by
  rcases a with ⟨i,k,f⟩
  cases u : s.delayed
  · simp [extra,u]; exact eq_comm
  cases r : pricedSeparately b
  · simp [extra,u,r]
  simp only [extra,u,r,if_true,Calculated,account,raw]
  cases base (basis b) s.period t d.data
  · simp
  cases h : recover .offset (episode (basis b) s.period t d.data)
      d.data.liability d.data.rates d.data.scale d.data.year d.data.proof with
  | none => simp
  | some a =>
    cases a
    simp [and_assoc]
    rintro rfl rfl
    rfl



theorem proper {b t v s} (h : review b t v=some s) (yes : b.x.chosen.positive=true)
    (paid : timelyPaid b t s.period=b.x.request.requested) (d : Terms) :
    s.balance=0 ∧ s.protected=false ∧ claim b t v=none ∧ extra b t s d=some zero ∧
      spent b.x t≤b.x.face := by
  obtain ⟨⟨a,c,p⟩,r,j⟩ := (review_iff ..).mp h
  obtain ⟨e,l,m⟩ := allocation a c p
  have early := throughTerm b t s.period
  have n : s.balance=0 := by omega
  have i : s.wrongful=false := by simpa [yes] using r
  have k : s.delayed=false := by
    simpa [show ¬timelyPaid b t s.period<quota b by omega] using j
  exact ⟨n,by simp [State.protected,i,k],by simp [claim,h,n],by simp [extra,k],by omega⟩



theorem offset {b t s d i k f} (h : extra b t s d=some (i,some k,f)) :
    ∃ p, d.data.proof=some p ∧
      Overdue.Period.Damage.proved (episode (basis b) s.period t d.data) p=true ∧
      i+k=max i p.loss.units ∧ ceiling (basis b) d.reach d.blame (i+k)=f := by
  rcases (extra_iff ..).mp h with ⟨_,e⟩|⟨_,_,_,g,c⟩
  · cases e
  obtain ⟨p,a,z,_,m,_⟩ := Overdue.Period.Damage.positive _ _ _ _ _ _ _ _ g
  exact ⟨p,a,z,m,c⟩



structure Answer where
  state : State
  titleVerified : Bool
  sanction : Option Charge
  deriving DecidableEq, Repr


def Answer.total (a : Answer) :=
  a.sanction.bind fun c => c.2.2.map fun n => a.state.balance+n

def answer (b : Book) (t : Moment) (v : Span) (d : Terms) (q : Option Judgment) :=
  (review b t v).map fun s =>
    Answer.mk s (q.any fun j => (execution b t v j).isSome) (extra b t s d)

def evaluate (b : Book) (t : Moment) (v : Span) (d : Terms) (q : Option Judgment) (o : Outside) :=
  (external b o,answer b t v d q)

theorem independence (b t v d q o o') :
    (evaluate b t v d q o).2=(evaluate b t v d q o').2 := rfl

theorem answer_iff (b t v d q a) :
    answer b t v d q=some a ↔
    Outcome b t v a.state ∧
    (a.titleVerified=true ↔ ∃ j, q=some j ∧ Title b t v j) ∧
    (∀ z, a.sanction=some z ↔
      (a.state.delayed=false ∧ z=zero) ∨
      (a.state.delayed=true ∧ pricedSeparately b=true ∧ Calculated b t a.state.period d z)) := by
  have law (s) (h : Outcome b t v s) :
      (q.any fun j => (execution b t v j).isSome)=true ↔ ∃ j, q=some j ∧ Title b t v j := by
    cases q with
    | none => simp [Option.any]
    | some j =>
      simp only [Option.any,Option.isSome_iff_exists,execution_iff,Option.some.injEq]
      exact ⟨fun ⟨_,a,_⟩ => ⟨j,rfl,a⟩,
        fun ⟨_,e,u⟩ => ⟨s.balance,e.symm ▸ u,s,h,rfl⟩⟩
  simp only [answer,Option.map_eq_some',review_iff,←extra_iff]
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨h,law _ h,fun _ => Iff.rfl⟩
  · rcases a with ⟨s,y,r⟩
    rintro ⟨h,m,c⟩
    have eq : r=extra b t s d := by
      cases x : r <;> cases z : extra b t s d
      · rfl
      · exact (x.symm.trans ((c _).mpr z))
      · exact (((c _).mp x).symm.trans z)
      · exact (((c _).mp x).symm.trans z)
    exact ⟨s,h,by rw [Bool.eq_iff_iff.mpr ((law s h).trans m.symm),eq]⟩




def change (b : Book) (yes : Bool) :=
  {b with x:={b.x with chosen:={b.x.chosen with positive:=yes}}}

theorem decision {b t v s} (h : review b t v=some s) (pos : 0<s.balance)
    (yes : Bool) (d : Terms) :
    review (change b yes) t v=some {s with wrongful:= !yes} ∧
    extra (change b yes) t {s with wrongful:= !yes} d=extra b t s d ∧
    (claim (change b yes) t v=some (addressed b t s.balance) ↔
      yes=false ∨ s.period.last<t.day) := by
  obtain ⟨f,_,l⟩ := (review_iff ..).mp h
  have k := (allocation f.1 f.2.1 f.2.2).1
  have enough : 0<quota b := by omega
  have switched : review (change b yes) t v=some {s with wrongful:= !yes} := by
    refine (review_iff ..).mpr ⟨f,?_,l⟩
    change (!yes)=true ↔ yes=false ∧ 0<quota b
    simp [enough]
  refine ⟨switched,rfl,?_⟩
  have g := stage switched pos
  change _ ↔ (change b yes).x.chosen.positive=false ∨ s.period.last<t.day
  rw [←g]
  simp [claim,switched,pos]
  intro _
  rfl



theorem oneRecovery {b t v d q o a i k z}
    (h : (evaluate b t v d (some q) o).2=some a) (ok : a.titleVerified=true)
    (cost : a.sanction=some (i,k,some z)) :
    execution b t v q=some a.state.balance ∧ a.total=some (a.state.balance+z) ∧
    a.state.balance+spent b.x t≤b.x.face ∧
    a.state.balance+Court.sum (episode (basis b) a.state.period t d.data).book.payments=quota b ∧
    a.state.balance+(received b.x t-received b.x q.suit.submitted)=q.awarded := by
  obtain ⟨s,r,_⟩ := (answer_iff ..).mp h
  obtain ⟨j,e,u⟩ := r.mp ok
  cases e
  have act := (execution_iff ..).mpr ⟨u,a.state,s,rfl⟩
  have m := recovers act
  exact ⟨act,by simp [Answer.total,cost],m.1,m.2.1,m.2.2.1⟩

end Dogma.Guarantee.BankNegative
