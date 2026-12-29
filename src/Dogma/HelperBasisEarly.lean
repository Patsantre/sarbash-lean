import Dogma.HelperBasisReceipt
import Dogma.Early




set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Ahead
open Actor PersonalOffer

def neighbourFile (f : File) (p : Purchase) :=
  let r := f.frame
  r.principal.debtor != r.principal.creditor && r.intact && r.remote && r.same &&
    r.principal.basis==.agreement && cashBond r.principal && inFull (plain f) &&
    r.proposal.time.earlier f.due && !f.otherDefect && !r.assigned &&
    f.exhibit==some ⟨r.principal,r.proposal,.fertilizer p⟩ && care r p

def Neighbour (f : File) (p : Purchase) :=
  f.frame.principal.debtor≠f.frame.principal.creditor ∧ f.frame.intact=true ∧
  Outsider f.frame ∧ Same f.frame ∧ f.frame.principal.basis=.agreement ∧
  f.frame.principal.conduct=.doAct ∧ (∃ k, f.frame.principal.object=.money k) ∧
  f.frame.proposal.what.units=f.frame.principal.units ∧
  f.frame.proposal.time.earlier f.due=true ∧ f.otherDefect=false ∧
  ¬Commissioned f.frame ∧
  f.exhibit=some ⟨f.frame.principal,f.frame.proposal,.fertilizer p⟩ ∧ ForBuyer f.frame p

theorem neighbour_iff (f p) : neighbourFile f p=true ↔ Neighbour f p := by
  simp [neighbourFile,Neighbour,cashBond_iff,inFull,plain,remote_iff,same_iff,
    care_iff,←assigned_iff,and_assoc]

theorem staysEarly (f p) (h : Neighbour f p) : ¬Arrears (plain f) ∧ ¬Within f := by
  obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := h
  simp only [Moment.before_iff] at a
  constructor
  · rintro ⟨_,k,_⟩
    simp only [plain,Moment.before_iff] at k
    omega
  · rintro ⟨_,_,_,_,_,_,_,_,k,_⟩
    simp only [Moment.through_iff] at k
    omega

def asOffered (f : File) (p : Purchase) : Tender :=
  {plain f with assistance:=[⟨p.neighbour,p.buyer,p.knowsFirmIntention,
    care f.frame p,p.ownRisk,.unknown⟩]}

theorem original (f p) (h : Neighbour f p) :
    grounds .examples (asOffered f p)=[.management] ∧
    grounds .listed (asOffered f p)=[] ∧
    (must .examples (asOffered f p)=true ↔ f.personal=[]) := by
  have a := (neighbour_iff f p).mpr h
  have k : f.due.earlier f.frame.proposal.time=false := by
    have z := h.2.2.2.2.2.2.2.2.1
    simp only [Moment.before_iff] at z
    apply Bool.eq_false_iff.mpr
    simp only [Ne,Moment.before_iff]
    omega
  simp only [neighbourFile,Bool.and_eq_true,Bool.not_eq_true',and_assoc] at a
  obtain ⟨_,_,o,g,_,_,_,_,d,u,_,b⟩ := a
  obtain ⟨w,_,j,_,_,_,_,_,l,r⟩ := (care_iff ..).mp b
  cases e : f.personal <;> simp [e,List.isEmpty,must,usable,grounds,asOffered,Tender.overdue,neighbour,plain,o,g,u,k,w,j,l,r,b,d,
    show f.frame.proposal.what.units=f.frame.principal.units from h.2.2.2.2.2.2.2.1,inFull]

inductive Timing where
  | due
  | missing
  | different
  | prior (answer : Early.Signal)
  deriving Repr, DecidableEq

def clock (f : File) (s : Early.Scope) (q : Option Early.Setting) : Timing :=
  match q with
  | none => .missing
  | some x => if x.claim==f.frame.principal && !x.interestFreeLoan then
      .prior (Early.right s .illustration x) else .different

def Permitted (f : File) (s : Early.Scope) (q : Option Early.Setting) :=
  ∃ x, q=some x ∧ x.claim=f.frame.principal ∧ x.interestFreeLoan=false ∧
    ¬ Early.Grounded (Early.business s x) x false ∧
    (Early.business s x=false ∨ Early.Grounded (Early.business s x) x true)

theorem permit_iff (f s q) : clock f s q=.prior .yes ↔ Permitted f s q := by
  cases q with
  | none => simp [clock,Permitted]
  | some x =>
    simp only [clock,Permitted,Option.some.injEq,exists_eq_left']
    split <;> simp_all [Early.right,(Early.decision_iff ..).1,Early.Permit,and_assoc]

def mode (v : Reading) (f : File) (t : Timing) :=
  if !f.personal.isEmpty then Modality.mayDecline
  else if v==.examples && t==.prior .yes then .required else .unresolved

theorem duty (v f s q) : mode v f (clock f s q)=.required ↔
    f.personal=[] ∧ v=.examples ∧ Permitted f s q := by
  rw [←permit_iff]
  cases h : f.personal <;> simp [mode,h,List.isEmpty] <;> split <;> simp_all

end Dogma.Foreign.HelperBasis.Ahead
