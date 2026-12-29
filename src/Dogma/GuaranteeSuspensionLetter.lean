import Dogma.GuaranteePauseFile



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Docket.Advice

abbrev Detail := Topic × Bool
structure Decision where
  file : Case
  invoked : List Indication

def roles (x : Case) : Roles :=
  ⟨x.g.id,x.f.main.demand,x.g.parties.guarantor,x.g.parties.named,x.g.parties.principal⟩
def declared (d : Decision) :=
  d.invoked.all fun s => decide (s ∈ d.file.signs) && s.known.through d.file.start &&
    s.doc==d.file.g.id && s.request==d.file.f.main.demand
def reasons (d : Decision) := d.invoked.map fun s => (s.topic,s.positive)
structure Notice where
  doc : Key
  request : Key
  taken : Moment
  sender : Person
  recipient : Person
  grounds : List Detail
  days : Nat
  delivered : Option Moment

def tells (d : Decision) (n : Notice) :=
  n.taken==d.file.start && !d.invoked.isEmpty &&
  (reasons d).all (fun p => decide (p ∈ n.grounds)) &&
  n.grounds.all (fun p => decide (p ∈ reasons d))

theorem tells_iff (d n) : tells d n=true ↔
    n.taken=d.file.start ∧ d.invoked≠[] ∧ ∀ p, p ∈ reasons d ↔ p ∈ n.grounds := by
  have k : (!d.invoked.isEmpty)=true ↔ d.invoked≠[] := by cases d.invoked <;> simp [List.isEmpty]
  simp only [tells,Bool.and_eq_true,beq_iff_eq,k,List.all_eq_true,decide_eq_true_eq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun ⟨a,b⟩ p => ⟨a p,b p⟩,fun h => ⟨fun p => (h p).mp,fun p => (h p).mpr⟩⟩

def note (d : Decision) (n : Notice) (t : Moment) : Letter :=
  ⟨n.doc,n.request,n.sender,n.recipient,tells d n,some n.days,t,true⟩

def posted (d : Decision) (cut : Moment) (ns : List Notice) :=
  ns.bind fun n => match n.delivered with
  | some t => if t.through cut then [note d n t] else []
  | none => []

theorem delivered (d cut ns m) : m ∈ posted d cut ns ↔ ∃ n ∈ ns,
    ∃ t, n.delivered=some t ∧ t.through cut=true ∧ note d n t=m := by
  rw [posted,Joint.collect]
  apply exists_congr;intro n;apply and_congr_right;intro _
  cases n.delivered with
  | none => simp
  | some t => cases k : t.through cut <;> simp [k] <;> exact eq_comm

def Told (d : Decision) (cut limit : Moment) (ns : List Notice) (p : Person) :=
  ∃ n ∈ ns, ∃ t, n.delivered=some t ∧ t.through cut=true ∧
    n.doc=d.file.g.id ∧ n.request=d.file.f.main.demand ∧
    n.sender=d.file.g.parties.guarantor ∧ n.recipient=p ∧
    n.taken=d.file.start ∧ d.invoked≠[] ∧
    (∀ y, y ∈ reasons d ↔ y ∈ n.grounds) ∧ n.days=d.file.duration ∧
    d.file.start.through t=true ∧ t.through limit=true

def informed (d : Decision) (cut limit : Moment) (ns : List Notice) :=
  both (roles d.file) (suspension d.file) limit (posted d cut ns)

theorem exact (d cut limit ns) : informed d cut limit ns=true ↔
    ∀ p, p=d.file.g.parties.named ∨ p=d.file.g.parties.principal → Told d cut limit ns p := by
  rw [informed,both_iff]
  constructor
  · intro g p a
    obtain ⟨m,r,b,j,k,l,f,_,w,t,u⟩ := g p a
    obtain ⟨n,e,z,s,y,rfl⟩ := (delivered ..).mp r
    obtain ⟨q,m,i⟩ := (tells_iff ..).mp f
    exact ⟨n,e,z,s,y,b,j,k,l,q,m,i,Option.some.inj w,t,u⟩
  · intro g p a
    obtain ⟨n,e,z,s,y,b,j,k,l,q,m,i,w,t,u⟩ := g p a
    exact ⟨_,(delivered ..).mpr ⟨n,e,z,s,y,rfl⟩,b,j,k,l,
      (tells_iff ..).mpr ⟨q,m,i⟩,rfl,congrArg some w,t,u⟩



def review (d : Decision) (cut : Moment) (limit : Option Moment) (ns : List Notice) : Option Review.Timing :=
  if declared d && d.file.start.through cut &&
     d.file.g.parties.named != d.file.g.parties.principal &&
     d.file.g.parties.named != d.file.g.parties.guarantor &&
     d.file.g.parties.principal != d.file.g.parties.guarantor &&
     limit.all (d.file.start.through ·) then
    if informed d cut (limit.getD d.file.start) ns then some .prompt
    else match limit with
      | none => some .unclear
      | some t => if t.earlier cut then some .late else some .waiting
  else none

theorem prompt_iff (d cut limit ns) : review d cut limit ns=some .prompt ↔
    (∀ s ∈ d.invoked, s ∈ d.file.signs ∧ s.known.through d.file.start=true ∧
      s.doc=d.file.g.id ∧ s.request=d.file.f.main.demand) ∧
    d.file.start.through cut=true ∧ d.file.g.parties.named≠d.file.g.parties.principal ∧
    d.file.g.parties.named≠d.file.g.parties.guarantor ∧
    d.file.g.parties.principal≠d.file.g.parties.guarantor ∧
    (∀ t, limit=some t → d.file.start.through t=true) ∧
    ∀ p, p=d.file.g.parties.named ∨ p=d.file.g.parties.principal →
      Told d cut (limit.getD d.file.start) ns p := by
  rw [←exact]
  cases limit <;> simp [review,declared,List.all_eq_true,Option.all,and_assoc] <;>
    split <;> simp_all <;> split <;> simp_all

end Dogma.Guarantee.Pause.Docket.Advice
