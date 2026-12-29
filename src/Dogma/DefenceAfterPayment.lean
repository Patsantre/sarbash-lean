import Dogma.AlertPortionStability





set_option autoImplicit false

namespace Dogma.Personal.Alert.AfterPayment
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover)
open Secondary.Triangle (Money)


structure Reference where
  debt : Bond
  instrument : Key
  surety : Person
  call : Key
  deriving DecidableEq, Repr

def reference (c : Cover) (f : File) : Reference :=
  ⟨c.original,c.i.id,c.i.surety,f.p.callId⟩




structure Dates where
  ref : Reference
  arose : Moment
  learned : Option Moment
  expires : Option Moment
  deriving DecidableEq, Repr




structure History where
  raw : File
  dates : Key → Dates
  owner : Key → Reference
  statement : Sent → Option (Reference × Defect)
  enclosure : Sent → Option (Reference × Paper)

def Known (h : History) (d : Defect) (t : Moment) :=
  ∃ u, (h.dates d.id).learned = some u ∧ u.earlier t = true

def InForce (h : History) (d : Defect) (t : Moment) :=
  (h.dates d.id).arose.earlier t = true ∧ d.available.earlier t = true ∧
    ∀ e, (h.dates d.id).expires = some e → t.earlier e = true

def knew (h : History) (d : Defect) (t : Moment) :=
  (h.dates d.id).learned.any (fun u => u.earlier t)

def alive (h : History) (d : Defect) (t : Moment) :=
  (h.dates d.id).arose.earlier t && d.available.earlier t &&
    (h.dates d.id).expires.all (fun e => t.earlier e)

theorem knew_iff (h d t) : knew h d t = true ↔ Known h d t := by
  cases u : (h.dates d.id).learned <;> simp [knew,Known,u,Option.any]

theorem alive_iff (h d t) : alive h d t = true ↔ InForce h d t := by
  cases e : (h.dates d.id).expires <;> simp [alive,InForce,e,Option.all,and_assoc]



def Registered (c : Cover) (h : History) :=
  EventKeys.Unique (h.raw.issues.map Defect.id) ∧
  (∀ d ∈ h.raw.issues, (h.dates d.id).ref = reference c h.raw ∧
    ∀ e, (h.dates d.id).expires = some e → d.available.earlier e = true) ∧
  ∀ p ∈ h.raw.proof, h.owner p.id = reference c h.raw

def registered (c : Cover) (h : History) :=
  EventKeys.distinct (h.raw.issues.map Defect.id) &&
  h.raw.issues.all (fun d => (h.dates d.id).ref == reference c h.raw &&
    (h.dates d.id).expires.all (fun e => d.available.earlier e)) &&
  h.raw.proof.all (fun p => h.owner p.id == reference c h.raw)

theorem registered_iff (c h) : registered c h = true ↔ Registered c h := by
  have ends (d : Defect) :
      (h.dates d.id).expires.all (fun e => d.available.earlier e) = true ↔
        ∀ e, (h.dates d.id).expires = some e → d.available.earlier e = true := by
    cases (h.dates d.id).expires <;> simp [Option.all]
  simp only [registered,Registered,Bool.and_eq_true,List.all_eq_true,ends,beq_iff_eq,
    EventKeys.distinct_iff,and_assoc]

def said (c : Cover) (h : History) (e : Sent) :=
  h.raw.issues.any fun d => e.id == d.id &&
    h.statement e == some (reference c h.raw,d) &&
    (h.dates d.id).arose.through e.received &&
    (h.dates d.id).learned.any (fun t => t.through e.received)

def attached (c : Cover) (h : History) (e : Sent) :=
  h.raw.proof.any fun p => e.id == p.id && h.enclosure e == some (reference c h.raw,p)



def retain (h : History) (d : Defect) :=
  !d.available.earlier h.raw.stop || (alive h d h.raw.stop && knew h d h.raw.stop)



def before (c : Cover) (h : History) : File :=
  { h.raw with
    issues := h.raw.issues.filter (retain h)
    told := h.raw.told.filter (said c h)
    sent := h.raw.sent.filter (attached c h) }

def Held (h : History) (d : Defect) :=
  d ∈ h.raw.issues ∧ InForce h d h.raw.stop ∧ Known h d h.raw.stop

theorem held_iff (c h d) : Surplus.Available (before c h) d ↔ Held h d := by
  simp only [Surplus.Available,before,List.mem_filter,Held,retain]
  constructor
  · rintro ⟨⟨m,r⟩,u⟩
    simp only [u,Bool.not_true,Bool.false_or,Bool.and_eq_true,alive_iff,knew_iff] at r
    exact ⟨m,r⟩
  · rintro ⟨m,l,k⟩
    exact ⟨⟨m,by simp [(alive_iff ..).mpr l,(knew_iff ..).mpr k]⟩,l.2.1⟩

theorem facts_iff {c h} (r : Registered c h) (birth ps ok) :
    Surplus.Facts c birth ps ok (before c h) ↔ Surplus.Facts c birth ps ok h.raw := by
  constructor
  · intro e
    exact ⟨e.names,e.complete,e.born,e.ordered,e.payments,e.called,e.suit,e.positive,
      e.cover,e.events,r.1,e.papers,e.standard⟩
  · intro e
    exact ⟨e.names,e.complete,e.born,e.ordered,e.payments,e.called,e.suit,e.positive,
      e.cover,e.events,Surplus.filterOnce _ e.issues _,e.papers,e.standard⟩


def instruct (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence)
    (h : History) (x : Filing) (w : Basis) (v : View) : Option Surplus.Brief :=
  if registered c h then inquire c birth ps ok (before c h) x w v else none

def Docket (c : Cover) (birth : Moment) (ps : List Money) (ok : Evidence)
    (h : History) (x : Filing) :=
  Registered c h ∧ Presented c h.raw x ∧ Surplus.Facts c birth ps ok h.raw

theorem instruct_iff (c birth ps ok h x w v b) :
    instruct c birth ps ok h x w v = some b ↔
      Docket c birth ps ok h x ∧ b = Surplus.brief c ps (before c h) w v := by
  by_cases r : Registered c h
  · simp only [instruct,registered_iff,r,if_true,inquire_iff,facts_iff r,Docket,true_and,and_assoc]
    rfl
  · simp [instruct,registered_iff,Docket,r]

theorem duty_iff (c birth ps ok h x w v d) :
    (∃ b, instruct c birth ps ok h x w v = some b ∧ d ∈ b.instruction.mustTell) ↔
    Docket c birth ps ok h x ∧ Trigger c h.raw w ∧ Held h d := by
  by_cases r : Registered c h
  · simp only [instruct,registered_iff,r,if_true,Portion.duty_iff,facts_iff r,
      held_iff,Docket,true_and,and_assoc]
    rfl
  · simp [instruct,registered_iff,Docket,r]

theorem initial {c birth ps ok h x w v b}
    (hb : instruct c birth ps ok h x w v = some b) :
    Surplus.ask c birth ps ok (before c h) w v = some b := by
  obtain ⟨⟨r,_,f⟩,k⟩ := (instruct_iff ..).mp hb
  exact (Surplus.ask_iff ..).mpr ⟨(facts_iff r ..).mpr f,k⟩

theorem omitted_iff {c birth ps ok h x w v b}
    (hb : instruct c birth ps ok h x w v = some b) (d : Defect) :
    d ∈ b.instruction.notTold ↔ Trigger c h.raw w ∧ Held h d ∧
      ¬ Surplus.Reply h.raw d.available d.id (before c h).told := by
  have a := initial hb
  rw [Surplus.omission a,trigger_iff ((Surplus.ask_iff ..).mp a).1,held_iff]
  rfl

theorem proof_iff {c birth ps ok h x w v b}
    (hb : instruct c birth ps ok h x w v = some b) (g : Paper) :
    (g ∈ b.instruction.mustSend ↔ Trigger c h.raw w ∧ Relevant (before c h) v g) ∧
    (g ∈ b.instruction.notSent ↔ Trigger c h.raw w ∧ Withheld (before c h) v g) := by
  have a := initial hb
  rw [papers_iff a,withheld_iff a,trigger_iff ((Surplus.ask_iff ..).mp a).1]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem oneKey {α : Type} (key : α → Key) {xs : List α} {x y : α}
    (u : EventKeys.Unique (xs.map key)) (m : x ∈ xs) (n : y ∈ xs)
    (e : key x = key y) : x = y := by
  induction xs with
  | nil => cases m
  | cons a as ih =>
    cases u with
    | add no tail =>
      rcases List.mem_cons.mp m with rfl | p <;> rcases List.mem_cons.mp n with rfl | q
      · rfl
      · exact (no (List.mem_map.mpr ⟨_,q,e.symm⟩)).elim
      · exact (no (List.mem_map.mpr ⟨_,p,e⟩)).elim
      · exact ih tail p q



theorem enclosure_iff {c birth ps ok h x} (f : Docket c birth ps ok h x)
    {p : Paper} (m : p ∈ h.raw.proof) :
    Surplus.Reply (before c h) p.available p.id (before c h).sent ↔
      ∃ e ∈ h.raw.sent, e.sender = c.original.debtor ∧ e.target = c.i.surety ∧
        sameMatter h.raw.p e = true ∧ e.id = p.id ∧
        p.available.through e.received = true ∧ e.received.earlier h.raw.stop = true ∧
        h.enclosure e = some (reference c h.raw,p) := by
  obtain ⟨_,_,_,_,_,_,debt,who,_⟩ := f.2.2.names
  simp only [Surplus.Reply,before,List.mem_filter,attached,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,debt,who,sameMatter_iff]
  constructor
  · rintro ⟨e,⟨a,g,b,i,l⟩,d,s,t,k,u,z⟩
    have eq := oneKey Paper.id f.2.2.papers b m (i.symm.trans k)
    exact ⟨e,a,d,s,t,k,u,z,eq ▸ l⟩
  · rintro ⟨e,a,d,s,t,k,u,z,l⟩
    exact ⟨e,⟨a,p,m,k,l⟩,d,s,t,k,u,z⟩

theorem statement_iff {c birth ps ok h x} (f : Docket c birth ps ok h x)
    {d : Defect} (m : d ∈ h.raw.issues) :
    Surplus.Reply h.raw d.available d.id (before c h).told ↔
      ∃ e ∈ h.raw.told, e.sender = c.original.debtor ∧ e.target = c.i.surety ∧
        sameMatter h.raw.p e = true ∧ e.id = d.id ∧
        d.available.through e.received = true ∧ e.received.earlier h.raw.stop = true ∧
        h.statement e = some (reference c h.raw,d) ∧
        (h.dates d.id).arose.through e.received = true ∧
        ∃ u, (h.dates d.id).learned = some u ∧ u.through e.received = true := by
  obtain ⟨_,_,_,_,_,_,debt,who,_⟩ := f.2.2.names
  have learn (g : Defect) (e : Sent) :
      (h.dates g.id).learned.any (fun t => t.through e.received) = true ↔
      ∃ u, (h.dates g.id).learned = some u ∧ u.through e.received = true := by
    cases (h.dates g.id).learned <;> simp [Option.any]
  simp only [Surplus.Reply,before,List.mem_filter,said,List.any_eq_true,
    Bool.and_eq_true,beq_iff_eq,debt,who,sameMatter_iff,learn,and_assoc]
  constructor
  · rintro ⟨e,a,⟨g,b,i,l,j,n⟩,r,s,t,k,u,z⟩
    have eq := oneKey Defect.id f.1.1 b m (i.symm.trans k)
    subst g
    exact ⟨e,a,r,s,t,k,u,z,l,j,n⟩
  · rintro ⟨e,a,r,s,t,k,u,z,l,j,n⟩
    exact ⟨e,a,⟨d,m,k,l,j,n⟩,r,s,t,k,u,z⟩

end Dogma.Personal.Alert.AfterPayment
