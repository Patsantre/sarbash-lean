import Dogma.OffsetLocal
import Dogma.OffsetAtReceipt
import Dogma.OffsetTimelineAccount
set_option autoImplicit false
set_option maxHeartbeats 4900000
namespace Dogma.Plural.Against.Timeline.Specific
open Passive Offset.LocalKey




structure Folder where
  body : Inquiry
  other : Option Deal

def index (a : Case) : Index :=
  let l := a.loan.file
  let r := a.price.b
  match a.speaker with
  | .borrower => ⟨l.key,l.deal,r.key,r.deal⟩
  | .lender => ⟨r.key,r.deal,l.key,l.deal⟩

def document (q : Folder) : Document := ⟨q.body.a.said,q.other⟩



def reserve (q : Inquiry) := q.a.loan.file.key + q.work.job.key + q.work.priceKey + 1
def code (q : Inquiry) := exchange q.a.loan.file.key (reserve q)

theorem faithful (q a b) : code q a=code q b ↔ a=b := by
  exact ⟨fun h => by simpa only [code,involution] using congrArg (code q) h,congrArg (code q)⟩

theorem apart (q : Inquiry) : code q q.work.job.key≠q.a.loan.file.key ∧
    code q q.work.priceKey≠q.a.loan.file.key := by
  have f (a b c : Nat) : exchange a (a+b+c+1) b≠a ∧ exchange a (a+b+c+1) c≠a := by
    have i : b≠a+b+c+1 := by omega
    have j : c≠a+b+c+1 := by omega
    simp [exchange,i,j]
    have h : a+b+c+1≠a := by omega
    constructor <;> split <;> assumption
  exact f _ _ _

def line (q : Inquiry) (e : Step) :=
  if e.deal=q.a.price.b.deal then {e with what:={e.what with which:=code q e.what.which}}
    else e

def project (q : Inquiry) : Project :=
  let p := q.work
  let d := p.delivered
  {p with job:={p.job with key:=code q p.job.key},priceKey:=code q p.priceKey, delivered:={d with what:={d.what with forKey:=code q d.what.forKey}}}

def notice (q : Inquiry) : Item Offset.Statement :=
  let n := q.a.said
  match q.a.speaker with
  | .borrower => {n with what:={n.what with active:=code q n.what.active}}
  | .lender => {n with what:={n.what with passive:=code q n.what.passive}}

def assign (q : Inquiry) :=
  let a := q.a
  let b := a.price.b
  {a with price:={a.price with b:={b with key:=code q b.key,source:=code q b.source}},said:=notice q}

def adapt (q : Inquiry) := {q with work:=project q,a:=assign q,es:=q.es.map (line q)}

def examine (q : Folder) : Except Fault (Option AccountPair) :=
  (identify (index q.body.a) (document q)).map fun _ => run (adapt q.body)

theorem heard (q z) : examine q=.ok (some z) ↔
    Identifies (index q.body.a) (document q) ∧ clean (adapt q.body)=true ∧ z=answer (adapt q.body) := by
  unfold examine
  cases g : identify (index q.body.a) (document q) with
  | ok n => simp [Except.map,((Offset.LocalKey.identified ..).mp g).1,gives]
  | error e =>
    have f : ¬ Identifies (index q.body.a) (document q) := fun a => by
      have h := (Offset.LocalKey.identified _ _ _).mpr ⟨a,rfl⟩
      rw [g] at h;contradiction
    simp [Except.map,f]

theorem properWork (q : Inquiry) (e : Step) (t : Moment) :
    forWork (assign q) t (line q e)=forWork q.a t e := by
  have k (a b) : (code q a==code q b)=(a==b) := Bool.eq_iff_iff.mpr (by simp [faithful])
  cases h : e.what.act <;> by_cases j : e.deal=q.a.price.b.deal <;>
    simp [forWork,assign,line,j,h,k]

theorem sameFee (q : Inquiry) (t : Moment) (es : List Step) :
    feePaid (assign q) t (es.map (line q))=feePaid q.a t es := by
  induction es <;> simp_all [feePaid,properWork]

theorem untouchedLoan (q : Inquiry) (e : Step) (g : q.a.price.b.deal≠q.a.loan.file.deal) :
    event (assign q).loan (line q e)=event q.a.loan e := by
  by_cases j : e.deal=q.a.price.b.deal
  · simp [line,j,event,assign,g]
  · simp [line,j,assign]

theorem figures (q z) (h : examine q=.ok (some z)) :
    z.debt.due=q.body.a.loan.file.face-(z.paidOnLoan+z.extinguished) ∧
    z.works.openAmount=q.body.a.price.b.units-(z.paidOnWork+z.extinguished) ∧
    z.paidOnWork=feePaid q.body.a q.body.t q.body.es := by
  have g := (gives ..).mpr ((heard ..).mp h).2
  obtain ⟨a,b⟩ := extinguishedSeparately g
  exact ⟨a,b,(balanced g).2.2.2.2.2.trans (sameFee _ _ _)⟩

def asPaid (q : Folder) (own : Evidence) (u : ShareBack.Terms) :=
  (identify (index q.body.a) (document q)).map fun _ => equivalent (adapt q.body) own u

theorem comparable (q own u f) : asPaid q own u=.ok (some f) ↔
    ∃ z k,examine q=.ok (some z) ∧ 0<z.extinguished ∧ q.body.a.said.what.received=some k ∧
    f=⟨q.body.a.loan,q.body.a.via,k,comparison (adapt q.body) k z.extinguished,own,u⟩ := by
  have p : (adapt q.body).a.said.what.received=q.body.a.said.what.received := by
    unfold adapt assign notice
    cases q.body.a.speaker <;> rfl
  simp only [asPaid,examine]
  cases identify (index q.body.a) (document q) with
  | error e => simp [Except.map]
  | ok n =>
    simp only [Except.map,Except.ok.injEq,representation,p]
    rfl

end Dogma.Plural.Against.Timeline.Specific
