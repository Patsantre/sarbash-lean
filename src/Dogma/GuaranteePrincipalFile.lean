import Dogma.GuaranteePrincipal



set_option autoImplicit false
namespace Dogma.Guarantee.Review.Principal
open Guarantee.Call

inductive Sent where
  | notice
  | copy (text : Request)
  | annex (packet index : Nat) (leaf : Annexure)
structure Transfer where
  doc : Key
  demand : Key
  sender : Person
  recipient : Person
  time : Moment
  handed : Bool
  sent : Sent


structure Text where
  instrument : Key
  demand : Key
  byWhom : Person
  toWhom : Person
  form : Obligations.IndependentGuarantee.Presentation.Form
  subject : Asset
  requested : Nat
  ground : Key
  bodyStates : List Key
  deriving DecidableEq

def body (f : Request) : Text :=
  ⟨f.main.guarantee,f.main.demand,f.main.fromParty,f.main.toParty,
    f.form,f.subject,f.requested,f.ground,f.bodyStates⟩

def actions (f : Request) : Sent → List Action
  | .notice => [.notify]
  | .copy x => if body x=body f then [.copy] else []
  | .annex i j x =>
    if ((f.main::f.additions).get? i).bind (fun p => p.annexes.get? j) = some x then [.annex i j]
    else []

def message (f : Request) (m : Transfer) : Message :=
  ⟨m.doc,m.demand,m.sender,m.recipient,m.time,if m.handed then actions f m.sent else []⟩

def Proves (f : Request) (m : Transfer) (a : Action) :=
  m.handed=true ∧ match m.sent with
    | .notice => a=.notify
    | .copy x => a=.copy ∧ body x=body f
    | .annex i j x => a=.annex i j ∧ ∃ p, (f.main::f.additions).get? i=some p ∧
        p.annexes.get? j=some x

theorem copies (f m a) : a ∈ (message f m).tasks ↔ Proves f m a := by
  cases k : m.handed with
  | false => simp [message,Proves,k]
  | true =>
    cases t : m.sent <;> simp [message,Proves,k,t,actions]
    all_goals split <;> simp_all [Option.bind_eq_some]

def address (g : Undertaking) (f : Request) (cut : Moment) : Reference :=
  ⟨g.id,f.main.demand,g.parties.guarantor,g.parties.principal,cut⟩

def Performed (g : Undertaking) (f : Request) (cut : Moment) (xs : List Transfer) (d : Duty) :=
  ∃ m ∈ xs, m.doc=g.id ∧ m.demand=f.main.demand ∧ m.sender=g.parties.guarantor ∧
   m.recipient=g.parties.principal ∧ d.ready.through m.time=true ∧ m.time.through cut=true ∧
   Proves f m d.act

theorem performed_iff (g f cut xs d) :
    done (address g f cut) (xs.map (message f)) d=true ↔ Performed g f cut xs d := by
  rw [done_iff]
  constructor
  · rintro ⟨m,h,s,b,u,p,w,x,y⟩
    obtain ⟨j,n,rfl⟩ := List.mem_map.mp h
    exact ⟨j,n,s,b,u,p,w,x,(copies ..).mp y⟩
  · rintro ⟨j,n,s,b,u,p,w,x,y⟩
    exact ⟨_,List.mem_map.mpr ⟨j,n,rfl⟩,s,b,u,p,w,x,(copies ..).mpr y⟩

def accounted (v : View) (g : Undertaking) (cut : Moment) (id : Key) (p : Letter) :=
  match arrival v g cut id p with
  | .pending => true
  | .wrong | .uncertain => false
  | .arrived _ => match p.accompaniesRequest with
    | some true => p.inventoryKnown
    | some false => true
    | none => false
theorem future (v g cut id) (p : Letter) (later : (point p.sent).through cut=false) :
    accounted v g cut id p=true := by
  simp [accounted,arrival,later]




def claimTime (p : Letter) : Option Moment :=
  match p.delivery with
  | .received u | .deemed u => some (point u)
  | _ => none

def chronology (cut : Moment) (p : Letter) :=
  (claimTime p).all (fun t => !t.through cut || (point p.sent).through t)

theorem visible (cut p) : chronology cut p=true ↔
    ∀ t, claimTime p=some t → t.through cut=true → (point p.sent).through t=true := by
  cases h : claimTime p with
  | none => simp [chronology,h,Option.all]
  | some t => cases k : t.through cut <;> simp [chronology,h,k,Option.all]

def inventory (v : View) (g : Undertaking) (cut : Moment) (f : Request) :=
  f.main.inventoryKnown && f.additions.all (fun p =>
    chronology cut p && accounted v g cut f.main.demand p)

theorem known_iff (v g cut f) : inventory v g cut f=true ↔
    f.main.inventoryKnown=true ∧ ∀ p ∈ f.additions,
      (∀ t, claimTime p=some t → t.through cut=true → (point p.sent).through t=true) ∧
      accounted v g cut f.main.demand p=true := by
  simp only [inventory,Bool.and_eq_true,List.all_eq_true,visible]

theorem hidden (v g cut id p) (later : (point p.sent).through cut=false)
    (noReceipt : ∀ t, claimTime p=some t → t.through cut=false) :
    (chronology cut p && accounted v g cut id p)=true := by
  have h := (visible cut p).mpr (fun t u e => by rw [noReceipt t u] at e;contradiction)
  simp [h,future v g cut id p later]

structure Statement where
  allKnown : Bool
  due : List Duty
  missing : List Duty
  prompt : Timing
  complete : Bool

def report (v : View) (g : Undertaking) (cut : Moment) (f : Request)
    (xs : List Transfer) (deadline : Option Moment) :=
  match arrival v g cut f.main.demand f.main with
  | .arrived r =>
    if deadline.any (fun (t : Moment) => t.earlier r) then none
    else
      let ds := list v g cut f r
      let known := inventory v g cut f
      let ms := xs.map (message f)
      let ref := address g f cut
      some (Statement.mk known ds (openTasks ref ds ms)
        (timing ref ms ⟨.notify,r⟩ deadline .noticeOnly) (known && ds.all (done ref ms)))
  | _ => none

theorem fields {v g cut f xs last z} (h : report v g cut f xs last=some z) :
    ∃ r, Received v g cut f.main.demand f.main r ∧ z.due=list v g cut f r ∧
      z.allKnown=inventory v g cut f ∧
      z.prompt=timing (address g f cut) (xs.map (message f)) ⟨.notify,r⟩ last .noticeOnly ∧
      (∀ d, d ∈ z.missing ↔ d ∈ z.due ∧ ¬Performed g f cut xs d) ∧
      (z.complete=true ↔ z.allKnown=true ∧ ∀ d ∈ z.due, Performed g f cut xs d) := by
  unfold report at h
  cases e : arrival v g cut f.main.demand f.main <;> simp only [e] at h <;> try contradiction
  split at h
  · contradiction
  cases h
  exact ⟨_,(arrival_iff ..).mp e,rfl,rfl,rfl,
    fun d => by simp only [remaining,performed_iff],
    by simp only [Bool.and_eq_true,List.all_eq_true,performed_iff]⟩

theorem inOrder {v g cut f xs last z} (h : report v g cut f xs last=some z)
    (yes : z.complete=true) (p : Letter) (mem : p ∈ f.additions)
    (u : Moment) (k : claimTime p=some u) (t : u.through cut=true) :
    (point p.sent).through u=true := by
  obtain ⟨_,_,_,a,_,_,r⟩ := fields h
  have m := (r.mp yes).1
  rw [a] at m
  exact (((known_iff ..).mp m).2 p mem).1 u k t

theorem exists_iff (v g cut f xs last) : (∃ z, report v g cut f xs last=some z) ↔
    ∃ r, Received v g cut f.main.demand f.main r ∧
      ∀ t, last=some t → t.earlier r=false := by
  simp only [←arrival_iff,report]
  cases arrival v g cut f.main.demand f.main <;> cases last <;> simp [Option.any]
  split <;> simp_all

theorem prompt {v g cut f xs last z r} (h : report v g cut f xs last=some z)
    (k : Received v g cut f.main.demand f.main r) :
    z.prompt=.prompt ↔ ∃ m ∈ xs, m.doc=g.id ∧ m.demand=f.main.demand ∧
      m.sender=g.parties.guarantor ∧ m.recipient=g.parties.principal ∧
      r.through m.time=true ∧ m.time.through cut=true ∧ Proves f m .notify ∧
      (m.time=r ∨ ∃ t, last=some t ∧ m.time.through t=true) := by
  obtain ⟨y,p,_,_,time,_⟩ := fields h
  have same := Status.arrived.inj (((arrival_iff ..).mpr p).symm.trans ((arrival_iff ..).mpr k))
  subst y
  rw [time,prompt_iff]
  simp only [or_true,true_and]
  constructor
  · rintro ⟨m,u,x,d⟩
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp u
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,copies] at x
    exact ⟨a,j,x.1.1.1.1.1.1,x.1.1.1.1.1.2,x.1.1.1.1.2,x.1.1.1.2,x.1.1.2,x.1.2,x.2,d⟩
  · rintro ⟨a,j,u,w,y,p,b,c,e,d⟩
    refine ⟨_,List.mem_map.mpr ⟨a,j,rfl⟩,?_,d⟩
    simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,copies]
    exact ⟨⟨⟨⟨⟨⟨u,w⟩,y⟩,p⟩,b⟩,c⟩,e⟩

end Dogma.Guarantee.Review.Principal
