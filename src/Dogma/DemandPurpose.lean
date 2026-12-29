import Dogma.FaithPayments
import Dogma.Quality
import Dogma.GuaranteePleas




set_option autoImplicit false
namespace Dogma.Faith.Particular.Purpose
open Dogma.Guarantee

structure Record where
  cover : Cover
  packet : Guarantee.Call.Request
  marks : List Review.Appearance
  history : List (Item Delivery)
  horizon : Moment

def form (r : Record) : Review.Inquiry :=
  let k := r.cover
  ⟨k.document,k.sending.filing,k.secured.key,k.secured.units,r.marks,
    k.sending.filing.required.map (·.kind),k.sending.since,k.document.last,r.packet.main.sent⟩

def request (r : Record) (goal : Bool) : Item Call :=
  let p := r.packet.main
  ⟨p.demand,p.guarantee,Review.point p.sent,
    ⟨r.cover.document.secured,p.fromParty,p.toParty,r.cover.document.parties.principal,true,goal⟩⟩

def filings (r : Record) :=
  let f := r.packet
  let b := r.cover.secured
  let p := f.main
  let t := Review.point p.sent
  Review.cleared (form r) f .demand && f.requested==b.units &&
    Review.arrived f == some p.sent && (Review.point r.cover.sending.step.atTime).earlier t &&
    p.demand != b.source &&
    r.history.all (fun e => !(e.deal==b.deal && e.time.through r.horizon) ||
      (e.time != t && e.uid != p.demand))

theorem filing_iff (r : Record) : filings r=true ↔
    Review.cleared (form r) r.packet .demand=true ∧ r.packet.requested=r.cover.secured.units ∧
    Review.arrived r.packet=some r.packet.main.sent ∧
    (Review.point r.cover.sending.step.atTime).earlier (Review.point r.packet.main.sent)=true ∧
    r.packet.main.demand≠r.cover.secured.source ∧
    ∀ e ∈ r.history, e.deal=r.cover.secured.deal → e.time.through r.horizon=true →
      e.time≠Review.point r.packet.main.sent ∧ e.uid≠r.packet.main.demand := by
  have opposite (x y : Bool) : (!x || y)=true ↔ (x=true → y=true) := by
    cases x <;> cases y <;> decide
  simp only [filings,Bool.and_eq_true,List.all_eq_true,opposite,beq_iff_eq,bne_iff_ne,and_imp,and_assoc]

def assess (r : Record) (goal : Bool) :=
  if filings r then
    evaluated r.cover r.cover.secured (request r goal) r.horizon r.history
  else none



inductive Mode where
  | illustration | evidence (marks : Evidence)

def goals : Mode → List Bool
  | .illustration => [true]
  | .evidence e => e.options

def outcomes (r : Record) (m : Mode) := (goals m).filterMap (assess r)

theorem selections {α β : Type} (f : α → Option β) (xs : List α) (y : β) :
    y ∈ xs.filterMap f ↔ ∃ g ∈ xs, f g=some y := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons a xs ih =>
    have u : (∃ g ∈ a::xs, f g=some y) ↔ f a=some y ∨ ∃ g ∈ xs, f g=some y := by
      simp only [List.mem_cons]
      constructor
      · rintro ⟨g,rfl|m,z⟩
        · exact .inl z
        · exact .inr ⟨g,m,z⟩
      · rintro (h|⟨g,m,z⟩)
        · exact ⟨a,.inl rfl,h⟩
        · exact ⟨g,.inr m,z⟩
    rw [u]
    cases h : f a <;> simp [List.filterMap,h,ih,eq_comm]

theorem answer_iff (r m a d bad) :
    (a,d,bad) ∈ outcomes r m ↔
      filings r=true ∧ ∃ g ∈ goals m,
        evaluated r.cover r.cover.secured (request r g) r.horizon r.history=some (a,d,bad) := by
  cases h : filings r <;> simp [outcomes,selections,assess,h]

theorem distinction {r m a d bad} (h : (a,d,bad) ∈ outcomes r m) :
    d=false ∧ Guarantee.Call.paperwork r.cover.document r.cover.sending.filing r.packet=true ∧
    ∃ g ∈ goals m, Matches r.cover r.cover.secured (request r g) r.horizon ∧
      (bad=true ↔ a.openAmount=0 ∧ g=true) := by
  obtain ⟨k,g,p,e⟩ := (answer_iff ..).mp h
  obtain ⟨u,_,_,_,defense,y⟩ := (inspectPayments ..).mp e
  exact ⟨defense,((Review.check_iff ..).mp ((filing_iff r).mp k).1).1,g,p,u,y⟩

theorem example_iff {r a d bad} (h : (a,d,bad) ∈ outcomes r .illustration) :
    d=false ∧ (bad=true ↔ a.openAmount=0) := by
  obtain ⟨v,_,g,m,_,p⟩ := distinction h
  simp [goals] at m
  exact ⟨v,by simpa [m] using p⟩

theorem received {r m a d} (h : (a,d,true) ∈ outcomes r m) :
    ∃ g ∈ goals m, g=true ∧ ∃ n,
      Received r.cover.secured (request r g).time
        (beforeCall r.cover.secured (request r g) r.history) n ∧ r.cover.secured.units≤n := by
  obtain ⟨_,g,p,e⟩ := (answer_iff ..).mp h
  obtain ⟨_,k,q⟩ := paidInFull _ _ _ _ _ _ _ e
  exact ⟨g,p,k,q⟩



def one (r : Record) (o : Quality.Order) (e : Quality.Event) (m : Mode) :=
  if o.claim=r.cover.secured ∧ r.history=[e.act] ∧
      e.act.time.earlier (Review.point r.packet.main.sent)=true ∧
      (Quality.inspect .together o e).finished=true
  then outcomes r m else []

theorem one_iff (r o e m x) :
    x ∈ one r o e m ↔ o.claim=r.cover.secured ∧ r.history=[e.act] ∧
      e.act.time.earlier (Review.point r.packet.main.sent)=true ∧
      Quality.Exact .together o e ∧ e.received=true ∧ x ∈ outcomes r m := by
  rw [one]
  split <;> simp_all [←and_assoc,Quality.complete_iff]
theorem proper {r o e a d bad} (h : (a,d,bad) ∈ one r o e .illustration) :
    d=false ∧ bad=true ∧ a.openAmount=0 := by
  obtain ⟨s,t,p,⟨w,l,_⟩,_,g⟩ := (one_iff ..).mp h
  obtain ⟨k,q⟩ := example_iff g
  obtain ⟨_,j,_,v⟩ := (answer_iff ..).mp g
  obtain ⟨_,_,_,z,_⟩ := (inspectPayments ..).mp v
  have x := (balance_iff ..).mpr z
  rw [s] at w l
  have direct := (direct_iff ..).mpr w
  have early : e.act.time.earlier (request r j).time=true := p
  have through : e.act.time.through (request r j).time=true := by simp [Moment.through,early]
  have y : a.openAmount=0 := by
    rw [←x]
    simp [t,balance,beforeCall,early,w.1,through,direct,volume,settle,l]
  exact ⟨k,q.mpr y,y⟩

end Dogma.Faith.Particular.Purpose
