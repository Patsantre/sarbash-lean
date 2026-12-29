import Dogma.JoinedAnswer
set_option autoImplicit false
namespace Dogma.Joined

def texts : List Text := [.could,.list,.words]
def methods : List Allocation := [.free,.covered]

namespace Events

def plans (f : Events) : List Plan :=
  texts.bind fun t => methods.bind fun a => f.other.noBar.options.map (fun b => ⟨t,a,b⟩)

def rows (f : Events) : List (Plan × Answer) :=
  if f.gate=.ready then f.plans.map (fun p => (p,f.calculateUnchecked p)) else []

theorem listed (f : Events) (p : Plan) :
    p ∈ f.plans ↔ f.other.noBar.allows p.noBar=true := by
  cases p with
  | mk t a b =>
    simp only [plans,Joint.collect,List.mem_map,Evidence.option_iff,Plan.mk.injEq]
    cases t <;> cases a <;> simp [texts,methods]

theorem exact_rows (f : Events) (p : Plan) (a : Answer) :
    (p,a) ∈ f.rows ↔ f.Admissible ∧ f.other.noBar.allows p.noBar=true ∧ f.Result p a := by
  unfold rows
  split
  · next h =>
    have k := (f.supported).mp h
    simp only [List.mem_map,Prod.mk.injEq,k,true_and]
    constructor
    · rintro ⟨v,member,rfl,s⟩
      exact ⟨(f.listed v).mp member,(f.exact k v _).mp s⟩
    · rintro ⟨e,b⟩
      exact ⟨p,(f.listed _).mpr e,rfl,f.complete k p a b⟩
  · next h => simp [←supported,h]

theorem real (f : Events) (t : Text) (k : Allocation) :
    (∃ b a, (Plan.mk t k b,a) ∈ f.rows) ↔ f.Admissible := by
  constructor
  · rintro ⟨b,a,inRows⟩; exact ((f.exact_rows _ _).mp inRows).1
  · intro h
    have u : ∃ b, f.other.noBar.allows b=true := by
      have e := h.2.2.2.2.2.1
      cases eq : f.other.noBar <;> simp_all [Evidence.allows]
    obtain ⟨b,g⟩ := u
    exact ⟨b,_,(f.exact_rows _ _).mpr ⟨h,g,f.sound h _⟩⟩

theorem noResult (f : Events) : f.rows=[] ↔ f.gate≠.ready := by
  constructor
  · intro e h
    obtain ⟨b,a,ok⟩ := (f.real .could .free).mpr (f.supported.mp h)
    rw [e] at ok
    cases ok
  · intro h
    exact if_neg h

theorem unique (f : Events) (p : Plan) (a b : Answer)
    (x : (p,a) ∈ f.rows) (y : (p,b) ∈ f.rows) : a=b := by
  obtain ⟨z,_,m⟩ := (f.exact_rows _ _).mp x
  exact (f.complete z p a m).symm.trans
    (f.complete z p b ((f.exact_rows _ _).mp y).2.2)

def compatible (f : Events) (x y : Nat) :=
  f.rows.any fun z => z.2.secured==x && z.2.preserved==y

theorem coherent (f : Events) (x y : Nat) :
    f.compatible x y=true ↔
    ∃ p a, f.Admissible ∧ f.other.noBar.allows p.noBar=true ∧ f.Result p a ∧
      a.secured=x ∧ a.preserved=y := by
  simp only [compatible,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨p,a⟩,m,v⟩
    obtain ⟨h,b,r⟩ := (f.exact_rows _ _).mp m
    exact ⟨p,a,h,b,r,v⟩
  · rintro ⟨p,a,h,b,r,u⟩
    exact ⟨(p,a),(f.exact_rows _ _).mpr ⟨h,b,r⟩,u⟩

theorem cannotMix (f : Events) (x y : Nat)
    (onTime : f.InTime) (whole : f.security.limit≤f.court.amount)
    (ne : x≠y) : f.compatible x y=false := by
  cases k : f.compatible x y with
  | false => rfl
  | true =>
    obtain ⟨p,a,h,_,r,rfl,rfl⟩ := (f.coherent _ _).mp k
    obtain rfl := f.complete h p a r
    have g := f.security_limit h p
    have z := (f.timely p).mpr onTime
    have v : f.cover p≤f.court.amount := Nat.le_trans g.2.1 (Nat.le_trans g.2.2.1 whole)
    exact False.elim (ne (show f.cover p=f.saved p by simp [saved,z,Nat.min_eq_left v]))

theorem allChapters (f : Events) (p : Plan) (a : Answer) (h : (p,a) ∈ f.rows) :
    Cession.Bundle.takeAll f.initial f.conveyance f.sale.date true .together [f.extra]=
      some (f.right.acquired,[{f.extra with holder:=a.holder}]) ∧
    a.credited+a.used+a.terminated=f.principal.amount ∧
    a.used+a.counterLeft=f.other.amount ∧ a.used≤a.ifServed ∧
    a.principalLeft=0 ∧
    Windup.Security.covered {} (f.ledger p) [f.answerTo] f.closing.when f.observed=a.preserved ∧
    a.credited+a.used+a.preserved≤f.principal.amount := by
  obtain ⟨g,_,ok⟩ := (f.exact_rows _ _).mp h
  obtain rfl := f.complete g p a ok
  refine ⟨(f.successors g).1,?_,(f.noDuplicate p).2.1,(f.ceiling g p).1,rfl,
    (f.sameSum g p).1,(f.notPaidTwice g p).2.1⟩
  simp only [calculateUnchecked,(f.finish g p).1,Option.getD_some]
  exact (f.notPaidTwice g p).1

end Events
end Dogma.Joined
