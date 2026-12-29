import Dogma.CareFinding


set_option autoImplicit false
namespace Dogma.Redress.Fault.Conduct.Notes.Dates
inductive At where | violation | deadline deriving Repr, DecidableEq
inductive Credit where | result | fresh deriving Repr, DecidableEq

def whenDue (z : Setting) (d : Need) := {z with i:={z.i with event:=d.due}}
def selected (r : At) (z : Setting) (d : Need) :=
  if r=.violation then z else whenDue z d

def standing (r : At) (z : Setting) (a : Extra) (d : Need) :=
  if scope (selected r z d) a then
    if valid z a then a.inForce else Evidence.conflict
  else .no

def choicesAt (r : At) (z : Setting) (a : Extra) (d : Need) :=
  if suitable z && z.extra==some a && a.more==[d] && d.due.through z.i.event then
    (standing r z a d).options.map (fun b => (b,requires z b))
  else []

def Single (z : Setting) (a : Extra) (d : Need) :=
  suitable z=true ∧ z.extra=some a ∧ a.more=[d] ∧ d.due.through z.i.event=true

theorem choices (r z a d b ds) : (b,ds)∈choicesAt r z a d ↔
    Single z a d ∧ (standing r z a d).allows b=true ∧ requires z b=ds := by
  unfold choicesAt
  split <;> simp_all [List.mem_map,Evidence.option_iff,Single,and_assoc]
  exact ⟨fun ⟨_,p,rfl,w⟩ => ⟨p,w⟩,fun ⟨p,w⟩ => ⟨_,p,rfl,w⟩⟩

theorem needed (r z a d ds) : (true,ds)∈choicesAt r z a d ↔
    Single z a d ∧ AtIssue (selected r z d) a ∧ valid z a=true ∧
    a.inForce.allows true=true ∧ requires z true=ds := by
  rw [choices]
  cases o : scope (selected r z d) a <;> cases p : valid z a <;>
    simp [standing,o,p,←applicable,Evidence.allows,and_assoc]

theorem former (z a d) (s : Single z a d) :
    choicesAt .violation z a d=alternatives z := by
  simp [choicesAt,standing,selected,alternatives,extraSource,s.1,s.2.1,s.2.2.1,s.2.2.2]

def tooSoon (z : Setting) (a : Extra) (d : Need) (r : Archive) (t : Moment) (p : Note) :=
  weight p t==.yes && linked z d p && r.acts.any (fun e => reports z d p e && e.time.earlier a.starts)

def admissibleProof (v : Credit) (z : Setting) (a : Extra) (d : Need) (r : Archive) (t : Moment) :=
  if v=.result then r else
    {r with notes:=r.notes.filter (fun p => !tooSoon z a d r t p)}

theorem retained (v z a d r t p) : p∈(admissibleProof v z a d r t).notes ↔
    p∈r.notes ∧ (v=.fresh → weight p t=.yes → linked z d p=true →
      ∀ e∈r.acts,reports z d p e=true → a.starts.through e.time=true) := by
  cases v
  · simp [admissibleProof]
  have law (s t : Moment) : ¬s.earlier t=true ↔ t.through s=true := by
    simp only [Moment.before_iff,Moment.through_iff]
    omega
  change p∈r.notes.filter (fun k => !tooSoon z a d r t k) ↔ _
  have no (u : Bool) : (!u)=true ↔ ¬u=true := by cases u <;> decide
  rw [List.mem_filter,no]
  simp only [tooSoon,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    intro _ g u e m v
    exact (law ..).mp (fun t => k ⟨⟨g,u⟩,e,m,v,t⟩)
  · rintro ⟨h,k⟩
    exact ⟨h,fun ⟨⟨g,u⟩,e,m,v,t⟩ => (law ..).mpr (k trivial g u e m v) t⟩

theorem afterStart (z a d r t)
    (h : evidence z (admissibleProof .fresh z a d r t) d t=.yes) :
    ∃ e∈r.acts,timely z d e=true ∧ a.starts.through e.time=true ∧
      ∃ p∈r.notes,p.time.through t=true ∧ linked z d p=true ∧
        weight p t=.yes ∧ reports z d p e=true := by
  obtain ⟨p,m,k,j,g,e,h',_,q,v,w⟩ := relies _ _ _ _ h
  obtain ⟨p',u⟩ := (retained ..).mp m
  have b : reports z d p e=true := by simp [reports,q,v,w]
  exact ⟨e,h',q,u rfl g j e h' b,p,p',k,j,g,b⟩

def filesAt (r : At) (v : Credit) (u : Dispute) (a : Extra) (d : Need) (t : Moment) :=
  let z := u.standardOfCare
  let w := Fault.record u.close t
  if wellFormed u.archive w then
    (choicesAt r z a d).map fun y =>
      (y.1,file {u with archive:=if y.1 then admissibleProof v z a d u.archive w else u.archive} y.2 t)
  else []

theorem available (r v u a d t b f) : (b,f)∈filesAt r v u a d t ↔
    wellFormed u.archive (Fault.record u.close t)=true ∧ Single u.standardOfCare a d ∧
    (standing r u.standardOfCare a d).allows b=true ∧
    file {u with archive:=if b then admissibleProof v u.standardOfCare a d u.archive (Fault.record u.close t) else u.archive}
      (requires u.standardOfCare b) t=f := by
  cases h : wellFormed u.archive (Fault.record u.close t) <;>
    simp [filesAt,h,List.mem_map]
  constructor
  · rintro ⟨⟨_,ds⟩,k,rfl,rfl⟩
    obtain ⟨m,w,rfl⟩ := (choices ..).mp k
    exact ⟨m,w,rfl⟩
  rintro ⟨m,w,rfl⟩
  exact ⟨(b,requires _ b),(choices ..).mpr ⟨m,w,rfl⟩,rfl,rfl⟩

theorem familiar (u : Dispute) (a d t) (h : Single u.standardOfCare a d) :
    filesAt .violation .result u a d t=files u t := by
  simp [filesAt,former _ _ _ h,admissibleProof,files]

end Dogma.Redress.Fault.Conduct.Notes.Dates
