import Dogma.OffsetBuilder
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Plural.Against
open Passive
namespace Assess



def dated (v : View) (a : Case) (last : Option Moment) : Offset.Pair :=
  let loan := {main a with expiry:=last}
  match a.speaker with
  | .borrower => ⟨loan,a.price,letter v a,none⟩
  | .lender => ⟨a.price,loan,letter v a,none⟩

def qualifies (u : Offset.Prescription) (v : View) (last : Option Moment) (a : Case) (t : Moment) :=
  ready a.loan && a.loan.file.group.payers.member a.via &&
  Offset.qualifies {expiry:=u} (dated v a last) t

theorem general (u v last a t) :
    qualifies u v last a t=true ↔ Ready a.loan ∧ a.via ∈ a.loan.file.group.payers.ids ∧
      Offset.Eligible {expiry:=u} (dated v a last) t := by
  simp [qualifies,ready_iff,Parties.member_iff,Offset.qualifies_iff,and_assoc]

def applyAgainst (u : Offset.Prescription) (v : View) (last : Option Moment)
    (a : Case) (t : Moment) (z : Book) : Accounts :=
  let n := if qualifies u v last a t then min z.due (capacity a) else 0
  ⟨if n = 0 then z else credit z a.via n,a.price.b.units - n,sum z.credits,n⟩

def before (a : Case) (t : Moment) (es : List Step) :=
  process a.loan (start a.loan) (Trace.snapshot es a.loan.file.deal t)



def read (u : Offset.Prescription) (v : View) (last : Option Moment)
    (a : Case) (t : Moment) (es : List Step) :=
  (fun _ => applyAgainst u v last (net a t es) t (before a t es)) <$> ledger v a t es

theorem read_iff (u v last a t es r) : read u v last a t es=some r ↔
    orderedMail a=true ∧ a.price.b.key ≠ a.loan.file.key ∧
    (∀ e ∈ es, e.uid ≠ a.said.uid ∧ e.time.earlier a.said.time = true) ∧
    Ready a.loan ∧ Trace.Admissible es ∧
    r=applyAgainst u v last (net a t es) t (before a t es) := by
  simp only [read,Option.map_eq_some,ledger_iff]
  constructor
  · rintro ⟨_,⟨m,d,p,q,h,_⟩,w⟩;exact ⟨m,d,p,q,h,w.symm⟩
  · rintro ⟨m,d,p,q,h,rfl⟩
    exact ⟨_,⟨m,d,p,q,h,rfl⟩,rfl⟩

theorem former (v a t es) : read .both v none a t es=ledger v a t es := by
  have p (b : Case) : dated v b none=file v b := by
    cases s : b.speaker <;> simp [dated,file,s,main]
  unfold read
  cases e : ledger v a t es with
  | none => rfl
  | some z =>
    have h := ((ledger_iff ..).mp e).2.2.2.2.2
    simp only [Option.map,h,applyAgainst,post,qualifies,p,entitled,before]
    rfl

theorem size (u v last a t es r) (h : read u v last a t es=some r) :
    let b := net a t es
    let z := before a t es
    (0 < r.used ↔ Ready a.loan ∧ a.via ∈ a.loan.file.group.payers.ids ∧
      Offset.Eligible {expiry:=u} (dated v b last) t ∧ 0 < z.due ∧
      0 < a.said.what.amount ∧ feePaid a t es < a.price.b.units) ∧
    r.counter+r.used + min (feePaid a t es) a.price.b.units=a.price.b.units ∧
    r.book.due+r.used=z.due ∧ r.cash=sum z.credits ∧
    sum r.book.credits=r.cash+r.used := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (read_iff ..).mp h
  dsimp only
  have k := general u v last (net a t es) t
  cases d : qualifies u v last (net a t es) t
  · rw [d] at k
    simp only [applyAgainst,d,Bool.false_eq_true,if_false,if_true]
    simp only [net] at k ⊢
    refine ⟨⟨by omega,fun w => by have := k.mpr ⟨w.1,w.2.1,w.2.2.1⟩; contradiction⟩,?_⟩
    simp <;> omega
  · obtain ⟨s,j,m⟩ := k.mp d
    simp only [applyAgainst,d,if_true]
    simp only [net,capacity] at s j m ⊢
    simp only [s,j,m,true_and]
    split
    · omega
    · simp [credit,sum] <;> omega

theorem active (u v last a t es r) (h : read u v last a t es=some r) (w : 0 < r.used) :
    let d := dated v (net a t es) last
    ∃ k, d.notice.what.received = some k ∧ k.through t = true ∧
      Offset.barred d.active k=false ∧
      (Offset.barred d.passive k=true → u=.author ∧ d.active.b.creditor=d.passive.b.debtor) := by
  obtain ⟨_,_,_,_,⟨k,hk,_,t0,clear⟩⟩ := (((size _ _ _ _ _ _ _ h).1.mp w).2.2.1)
  obtain ⟨_,_,_,_,a1,a2⟩ := clear
  simp only [Offset.operative,if_true] at t0 a1 a2
  simp only [←Offset.barred_iff] at a1 a2
  exact ⟨k,hk,t0,by simpa using a1,fun p => a2.resolve_left (fun g => g p)⟩
end Assess

def Project.assess (p : Project) (u : Offset.Prescription) (v : View) (last : Option Moment)
    (a : Case) (t : Moment) (es : List Step) :=
  (p.run v a t es).bind fun _ => Assess.read u v last a t es

theorem Project.both (p v a t es) : Project.assess p .both v none a t es=p.run v a t es := by
  rw [Project.assess,Assess.former]
  cases k : p.run v a t es with
  | none => rfl
  | some r => exact ((Project.exact ..).mp k).2.2.2
end Dogma.Plural.Against
