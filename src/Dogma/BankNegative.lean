import Dogma.GuaranteeJudgment
import Dogma.GuaranteeTrigger




set_option autoImplicit false

namespace Dogma.Guarantee.BankNegative
open Ceiling.Delay
open Review (Dates Span)
open Review.Parcel (Decision recognized consistent interval credited)



structure Entry where
  request : Call.Request
  stamps : List Review.Appearance
  decision : Decision

structure Book where
  x : Ceiling.Delay.Case
  peer : Option Entry := none

def sibling (x : Ceiling.Delay.Case) (p : Entry) :=
  {x with request:=p.request, stamps:=p.stamps, chosen:=p.decision}

def others (p : Option Entry) : Register.Docket :=
  match p with | none => [] | some e => [e.request]

def register (b : Book) (t : Moment) :=
  Register.discharge b.x.d.text b.x.d.filing b.x.face b.x.request
    (others b.peer) t b.x.paid

def received (x : Ceiling.Delay.Case) (t : Moment) := credited (Ceiling.Delay.record x) t x.paid
def spent (x : Ceiling.Delay.Case) (t : Moment) :=
  Ledger.total (Ledger.allowed x.d.text t) x.paid
def share (p : Option Entry) := (p.map (·.request.requested)).getD 0
def quota (b : Book) := min b.x.request.requested (b.x.face - share b.peer)
def paidElsewhere (b : Book) (t : Moment) :=
  (b.peer.map fun e => received (sibling b.x e) t).getD 0

theorem postings (x t) :
    received x t=Ledger.total (Ledger.applyTo x.d.text x.request.main.demand t) x.paid :=
  Court.allMoney ..


def packet (x : Ceiling.Delay.Case) (t : Moment) :=
  active x (Review.point x.request.main.sent) && active x t &&
  Unified.monetary x.d.text.object && three x.d.text.parties &&
  x.d.text.quantity==.fixed x.face && x.noPause==Evidence.yes &&
  Review.cleared (inquiry x) x.request .demand && Unified.fullFile (inquiry x) x.request

theorem approval (x t) : eligible x t=(packet x t && x.chosen.positive) := rfl

def check (x : Ceiling.Delay.Case) (t : Moment) (v : Span) :=
  if packet x t && recognized (Ceiling.Delay.record x) t x.chosen &&
      consistent (Ceiling.Delay.record x) t x.chosen x.paid
  then interval (Ceiling.Delay.record x) t .received v else none

def Checked (x : Ceiling.Delay.Case) (t : Moment) (v : Span) (w : Dates) : Prop :=
  active x (Review.point x.request.main.sent)=true ∧ active x t=true ∧
  Unified.monetary x.d.text.object=true ∧ three x.d.text.parties=true ∧
  x.d.text.quantity=.fixed x.face ∧ x.noPause=.yes ∧
  Review.cleared (inquiry x) x.request .demand=true ∧
  Unified.fullFile (inquiry x) x.request=true ∧
  recognized (Ceiling.Delay.record x) t x.chosen=true ∧ consistent (Ceiling.Delay.record x) t x.chosen x.paid=true ∧
  interval (Ceiling.Delay.record x) t .received v=some w

theorem check_iff (x t v w) : check x t v=some w ↔ Checked x t v w := by
  simp [check,packet,Checked,and_assoc]
  split <;> simp_all

theorem decisionTime {x t v w} (h : Checked x t v w) : x.chosen.made.through t=true := by
  obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h
  exact ((Review.Parcel.afterAll ..).mp r).2.2.2.2.1





def compatible (b : Book) (t : Moment) (v : Span) :=
  b.peer.all fun p =>
    (check (sibling b.x p) t v).isSome &&
    (decide (b.x.request.requested + p.request.requested ≤ b.x.face) ||
      received (sibling b.x p) b.x.chosen.made == p.request.requested)

def Compatible (b : Book) (t : Moment) (v : Span) : Prop :=
  ∀ p, b.peer=some p →
    (∃ u, Checked (sibling b.x p) t v u) ∧
    (b.x.request.requested+p.request.requested≤b.x.face ∨
      received (sibling b.x p) b.x.chosen.made=p.request.requested)

theorem compatible_iff (b t v) : compatible b t v=true ↔ Compatible b t v := by
  cases h : b.peer <;> simp [compatible,Compatible,h,Option.all,Option.isSome_iff_exists,check_iff]


def Posted (b : Book) (t : Moment) (n : Nat) : Prop :=
  Register.Supported b.x.d.text b.x.d.filing b.x.face t b.x.paid
    (b.x.request :: others b.peer) ∧ Trace.Admissible b.x.paid ∧
  n=min (b.x.face-spent b.x t) (b.x.request.requested-received b.x t)

theorem posted_iff (b t n) :
    (register b t).map (·.onDemand)=some n ↔ Posted b t n := by
  rw [Option.map_eq_some']
  constructor
  · rintro ⟨z,h,rfl⟩
    obtain ⟨a,c,_,d,e⟩ := (Register.discharge_iff ..).mp h
    exact ⟨a,c,by rw [e,d,postings]; rfl⟩
  · rintro ⟨a,c,rfl⟩
    refine ⟨⟨b.x.face,b.x.face-spent b.x t,min (b.x.face-spent b.x t) (b.x.request.requested-received b.x t)⟩,
      (Register.discharge_iff ..).mpr ⟨a,c,rfl,rfl,by rw [postings]⟩,rfl⟩

private theorem partition (g : Undertaking) (t : Moment) (f : Call.Request)
    (p : Option Entry) (es : Ledger.History) (sep : Register.Separate (f::others p))
    (covered : ∀ e ∈ es, Ledger.allowed g t e=true →
      ∃ r ∈ f::others p, Register.opened r e=true) :
    Ledger.total (Ledger.allowed g t) es =
      Ledger.total (Ledger.applyTo g f.main.demand t) es +
      ((p.map fun q => Ledger.total (Ledger.applyTo g q.request.main.demand t) es).getD 0) := by
  induction es with
  | nil => cases p <;> rfl
  | cons e es ih =>
    specialize ih (fun u m => covered u (.tail _ m))
    cases a : Ledger.allowed g t e with
    | false =>
      cases p <;> simp only [Ledger.total,Ledger.applyTo,a,Bool.false_and,if_false,
        Bool.false_eq_true,Nat.zero_add,Option.map,Option.getD] at ih ⊢ <;> exact ih
    | true =>
      obtain ⟨r,m,h⟩ := covered e (.head _) a
      have id := ((Register.open_iff ..).mp h).1.symm
      cases p with
      | none =>
        have eq : r=f := by simpa [others] using m
        subst r
        simp [Ledger.total,Ledger.applyTo,a,id] at ih ⊢
        omega
      | some q =>
        rw [Register.Separate] at sep
        have diff := sep.1 q.request (.head [])
        simp only [others,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl <;>
          simp [Ledger.total,Ledger.applyTo,a,id,diff,Ne.symm diff] at ih ⊢ <;> omega

theorem splitRegister {b t n} (h : Posted b t n) :
    spent b.x t=received b.x t+paidElsewhere b t ∧
    received b.x t≤b.x.request.requested ∧ paidElsewhere b t≤share b.peer ∧
    spent b.x t≤b.x.face := by
  obtain ⟨⟨_,sep,each,lim,covered⟩,_,_⟩ := h
  have sum := partition _ _ _ _ _ sep covered
  refine ⟨?_,?_,?_,lim⟩
  · rw [postings]
    unfold paidElsewhere
    simp only [postings]
    exact sum
  · rw [postings]
    exact (each _ (.head _)).2.2.2.2.2.1
  · cases p : b.peer with
    | none => simp [paidElsewhere,p,share]
    | some q =>
      rw [p] at each
      simp only [paidElsewhere,p,Option.map,Option.getD,postings]
      exact (each q.request (.tail _ (.head _))).2.2.2.2.2.1

theorem allocation {b t v w n} (a : Checked b.x t v w) (c : Compatible b t v)
    (h : Posted b t n) :
    n+received b.x t=quota b ∧ n+spent b.x t≤b.x.face ∧
    n+received b.x t≤b.x.request.requested := by
  obtain ⟨s,u,l,r⟩ := splitRegister h
  have full : b.x.request.requested+share b.peer≤b.x.face ∨ paidElsewhere b t=share b.peer := by
    cases e : b.peer with
    | none => exact .inr (by simp [paidElsewhere,e,share])
    | some p =>
      rcases (c _ e).2 with i|i
      · exact .inl i
      · have m := Court.later (Ceiling.Delay.record (sibling b.x p)) _ _ b.x.paid (decisionTime a)
        change received (sibling b.x p) b.x.chosen.made≤received (sibling b.x p) t at m
        simp only [paidElsewhere,e,Option.map,Option.getD,share] at l ⊢
        exact .inr (by omega)
  have z := h.2.2
  unfold quota
  omega
end Dogma.Guarantee.BankNegative
