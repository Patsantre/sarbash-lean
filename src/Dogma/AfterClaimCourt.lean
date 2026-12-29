import Dogma.AfterClaim




set_option autoImplicit false
namespace Dogma.Guarantee.AfterClaim
open BankNegative (Book State received spent quota paidElsewhere share sibling)
open Review (Span Clock)
open Ceiling.Delay (Judgment)

def SeparateIds (b : Book) (t : Moment) :=
  ∀ f ∈ calls b, ∀ e ∈ entries b t, e.uid≠f.main.demand



theorem inherited {b t v w n} (old : BankNegative.After.Facts b t v w n)
    (ids : SeparateIds b t) : Facts b t v w n := by
  obtain ⟨a,c,p⟩ := old
  have up := (BankNegative.splitRegister p).2.2.1
  obtain ⟨⟨fixed,sep,each,lim,linked⟩,trace,bal⟩ := p
  have covered : Register.Static.Supported b.x.d.text b.x.d.filing b.x.face t
      (entries b t) (calls b) := by
    refine ⟨by rw [fixed]; exact ⟨rfl,fun _ _ => rfl⟩,sep,?_,?_,?_⟩
    · intro f hf
      obtain ⟨i,j,k,l,m,r,s⟩ := each f hf
      have e := Ceiling.Delay.Court.allMoney (Ceiling.Delay.record {b.x with request:=f}) t b.x.paid
      refine ⟨i,j,k,l,m,?_,s⟩
      exact Nat.le_trans (Nat.le_of_eq e) r
    · rw [spentAt]
      exact lim
    · exact fun e he => linked e (List.mem_filter.mp he).1
  have space : room b t := by
    cases eq : b.peer with
    | none => exact .inr (by simp [paidElsewhere,share,eq])
    | some q =>
      rcases (c _ eq).2 with ok|done
      · exact .inl (by simpa [share,eq] using ok)
      · have le : received (sibling b.x q) b.x.chosen.made≤received (sibling b.x q) t :=
          Ceiling.Delay.Court.later _ _ _ _ (BankNegative.After.decisionTime a)
        apply Or.inr
        simp only [paidElsewhere,eq,Option.map,Option.getD,share] at up ⊢
        omega
  obtain ⟨i,j,k,l,_,m,r,s,_,_,u⟩ := a
  refine ⟨⟨i,j,k,l,m,r,s,ids _ (.head _),u⟩,⟨?_,space,covered⟩,
    Trace.ordered_subset trace _,by rw [fixed]; exact .inl rfl,bal⟩
  intro q eq
  obtain ⟨d,i',j',k',l',_,m',r',s',_,_,u'⟩ := (c _ eq).1
  have hq : q.request ∈ calls b := by simp [calls,eq,BankNegative.others]
  exact ⟨d,i',j',k',l',m',r',s',ids _ hq,u'⟩

theorem agrees {b t v s} (h : BankNegative.After.review b t v=some s)
    (ids : SeparateIds b t) :
    inspect b t v .common=some s ∧
    claim b t v .common .either=BankNegative.After.claim b t v := by
  obtain ⟨f,wrong,late⟩ := (BankNegative.After.review_iff ..).mp h
  have k := inherited f ids
  obtain ⟨_,_,_,_,_,_,_,_,a,c,_⟩ := f.1
  have ok : Act b t false ↔ b.x.chosen.positive=false := by
    simp only [←ordered_iff,ordered,seen,a,c,Bool.true_and,Bool.and_true,beq_iff_eq]
  have same : inspect b t v .common=some s :=
    (inspect_iff ..).mpr ⟨rfl,k,by rw [ok]; exact wrong,late⟩
  exact ⟨same,by simp only [claim,BankNegative.After.claim,same,h,available]⟩



theorem movement {b a t v w u n m} (i : Facts b a v w n) (j : Facts b t v u m)
    (le : a.through t=true) :
    m+(received b.x t-received b.x a)=n ∧ m≤n := by
  have p := (allocation i).1
  have q := (allocation j).1
  have r : received b.x a≤received b.x t := Ceiling.Delay.Court.later _ _ _ _ le
  omega


theorem combined {x p t v w u n m}
    (h : Facts ⟨x,some p⟩ t v w n) (j : Facts (BankNegative.reverse x p) t v u m) :
    spent x t+n+m≤x.face := by
  have split : spent x t=received x t+received (sibling x p) t := (partition h).1
  have a : n+received x t=min x.request.requested (x.face-p.request.requested) := (allocation h).1
  have d : m+received (sibling x p) t=min p.request.requested (x.face-x.request.requested) :=
    (allocation j).1
  have limit : spent x t≤x.face := (partition h).2.2.2
  omega

def executable (t : Moment) (q : Judgment) :=
  q.suit.submitted.earlier q.enforceable=true ∧ q.enforceable.through t=true ∧
    q.inForce=.yes ∧ 0<q.awarded ∧ q.awarded=q.suit.amount

instance (t : Moment) (q : Judgment) : Decidable (executable t q) := by
  unfold executable
  infer_instance

def collect (b : Book) (t : Moment) (v : Span) (u : Clock) (r : Reading) (q : Judgment) :=
  if executable t q ∧ claim b q.suit.submitted v u r=some q.suit then
    (debit b t v).map Prod.snd
  else none

theorem collect_iff (b t v u r q n) : collect b t v u r q=some n ↔
    executable t q ∧ Action b q.suit.submitted v u r q.suit ∧ ∃ w, Facts b t v w n := by
  have now : (debit b t v).map Prod.snd=some n ↔ ∃ w, Facts b t v w n := by
    rw [Option.map_eq_some']
    simp only [←debit_iff]
    exact ⟨fun ⟨⟨w,m⟩,h,e⟩ => ⟨w,(show m=n from e) ▸ h⟩,fun ⟨w,h⟩ => ⟨(w,n),h,rfl⟩⟩
  simp only [collect,←claim_iff,←now,←and_assoc]
  split <;> simp_all

theorem recovers {b t v u r q n} (h : collect b t v u r q=some n) :
    n+spent b.x t≤b.x.face ∧ n+received b.x t=quota b ∧
    n+(received b.x t-received b.x q.suit.submitted)=q.awarded ∧ n≤q.awarded := by
  obtain ⟨⟨a,c,_,_,d⟩,⟨_,w,m,f,_,_,e⟩,z,g⟩ := (collect_iff ..).mp h
  have l : q.suit.submitted.through q.enforceable=true := by simp [Moment.through,a]
  have k : q.suit.amount=m := congrArg Ceiling.Delay.Demand.amount e
  rw [d,k]
  exact ⟨(allocation g).2.1,(allocation g).1,movement f g (Ceiling.Delay.Court.keep _ _ _ l c)⟩

end Dogma.Guarantee.AfterClaim
