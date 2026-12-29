import Dogma.ConductParts
import Dogma.DemandPurpose




set_option autoImplicit false
namespace Dogma.ConductParts
open Faith.Particular Faith.Particular.Purpose

def cut (r : Record) := Guarantee.Review.point r.packet.main.sent



def aligned (s : Series) (r : Record) :=
  s.order.claim == r.cover.secured && r.history == s.receipts &&
  Trace.ordered s.acts && live s r.cover.arose &&
  s.acts.all fun x => x.uid != r.packet.main.demand && x.time != cut r

def Aligned (s : Series) (r : Record) :=
  s.order.claim = r.cover.secured ∧ r.history = s.receipts ∧
  Trace.Admissible s.acts ∧ Live s r.cover.arose ∧
  ∀ x ∈ s.acts, x.uid ≠ r.packet.main.demand ∧ x.time ≠ cut r

theorem aligned_iff (s r) : aligned s r = true ↔ Aligned s r := by
  simp [aligned,Aligned,Trace.ordered_iff,live_iff,List.all_eq_true,and_assoc]

def byCall (s : Series) (r : Record) :=
  exact s && s.acts.all fun x => x.time.earlier (cut r)

def Before (s : Series) (r : Record) :=
  ∀ x ∈ s.acts, x.time.earlier (cut r) = true

theorem byCall_iff (s r) : byCall s r = true ↔ Exact s ∧ Before s r := by
  simp [byCall,exact_iff,List.all_eq_true,Before]

abbrev Answer := Account × Bool × Bool
abbrev Observation := Bool × Bool × Answer



def observe (s : Series) (r : Record) (m : Purpose.Mode) : List Observation :=
  if aligned s r then
    (goals m).filterMap fun g => (assess r g).map fun x => (byCall s r,g,x)
  else []

def Accepts (m : Purpose.Mode) (g : Bool) : Prop :=
  match m with
  | .illustration => g = true
  | .evidence e => e.allows g = true

theorem goal_iff (m g) : g ∈ goals m ↔ Accepts m g := by
  cases m <;> simp [goals,Accepts,Evidence.option_iff]



def Basis (r : Record) (g : Bool) (a : Account) (d bad : Bool) : Prop :=
  let b := r.cover.secured
  let c := request r g
  let ys := beforeCall b c r.history
  filings r = true ∧ Matches r.cover b c r.horizon ∧ Trace.Admissible ys ∧
  (∀ x ∈ ys, x.uid ≠ c.uid ∧ x.uid ≠ b.source ∧ r.cover.arose.earlier x.time = true) ∧
  (∃ n, Received b (cut r) ys n ∧ Balances b.units n a) ∧
  d = false ∧ (bad = true ↔ a.openAmount = 0 ∧ g = true)

theorem basis_iff (r g a d bad) :
    assess r g = some (a,d,bad) ↔ Basis r g a d bad := by
  cases h : filings r with
  | false => simp [assess,h,Basis]
  | true => rw [assess,if_pos h,inspectPayments]; unfold Basis; rw [and_iff_right h]; rfl

theorem observe_iff (s r m q g a d bad) :
    (q,g,a,d,bad) ∈ observe s r m ↔ Aligned s r ∧
    (q = true ↔ Exact s ∧ Before s r) ∧ Accepts m g ∧ Basis r g a d bad := by
  have lift (u : Bool) : (Option.map (fun x => (byCall s r,u,x)) (assess r u)) =
      some (q,g,a,d,bad) ↔ byCall s r = q ∧ u = g ∧ assess r u = some (a,d,bad) := by
    cases assess r u <;> simp
  rw [← aligned_iff,← byCall_iff,← goal_iff,← basis_iff]
  cases h : aligned s r with
  | false => simp [observe,h]
  | true =>
    rw [observe,if_pos h,selections]
    simp only [lift,true_and]
    constructor
    · rintro ⟨u,hm,hq,rfl,hb⟩
      exact ⟨(Bool.eq_iff_iff ..).mp hq.symm,hm,hb⟩
    · rintro ⟨hq,hm,hb⟩
      exact ⟨g,hm,((Bool.eq_iff_iff ..).mpr hq).symm,rfl,hb⟩


def report (s : Series) (r : Record) (m : Purpose.Mode) :=
  (observe s r m).map fun z => z.2.2

theorem report_eq (s r m) :
    report s r m = if aligned s r then outcomes r m else [] := by
  unfold report observe outcomes
  cases aligned s r with
  | false => rfl
  | true =>
    simp only [if_true]
    induction goals m with
    | nil => rfl
    | cons a xs ih => cases h : assess r a <;> simp [List.filterMap,h,ih]

theorem preserves_outcomes (s r m) (h : Aligned s r) :
    report s r m = outcomes r m := by rw [report_eq,if_pos ((aligned_iff ..).mpr h)]


def joined (s : Series) (r : Record) (m : Purpose.Mode) : List Answer :=
  if byCall s r then report s r m else []

theorem joined_eq (s r m) :
    joined s r m = if aligned s r && byCall s r then outcomes r m else [] := by
  rw [joined,report_eq]
  cases aligned s r <;> cases byCall s r <;> rfl

theorem joined_iff (s r m x) :
    x ∈ joined s r m ↔ Aligned s r ∧ Exact s ∧ Before s r ∧ x ∈ outcomes r m := by
  rw [joined_eq]
  split <;> simp_all [aligned_iff,byCall_iff,← and_assoc]


theorem whole_history {s r} (l : Aligned s r) (x : Exact s) (t : Before s r) (g : Bool) :
    beforeCall r.cover.secured (request r g) r.history = s.acts := by
  have same (ys : List (Item Delivery)) (sub : ∀ y ∈ ys, y ∈ s.acts) :
      beforeCall r.cover.secured (request r g) ys = ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have m := sub y (by simp)
      have d := (x.each m).1.1.trans (congrArg Bond.deal l.1)
      have a : y.time.earlier (request r g).time = true := t y m
      specialize ih (fun z h => sub z (List.mem_cons_of_mem _ h))
      unfold beforeCall at *
      simp [List.filter,d,a,ih]
  rw [l.2.1,x.allTaken]
  exact same s.acts (fun _ h => h)

theorem atDemand {s r} (l : Aligned s r) (x : Exact s) (t : Before s r) (g : Bool) :
    balance r.cover.secured (request r g).time
      (beforeCall r.cover.secured (request r g) r.history) =
      ⟨r.cover.secured.units,0,0⟩ := by
  rw [whole_history l x t,← l.1]
  apply x.atCut
  intro y m
  have a : y.time.earlier (request r g).time = true := t y m
  simp [Moment.through,a]



theorem filing_eq {s r} (l : Aligned s r) (x : Exact s) :
    filings r = filings {r with history := []} := by
  have h : ∀ e ∈ r.history, e.deal = r.cover.secured.deal →
      e.time.through r.horizon = true →
      e.time ≠ Guarantee.Review.point r.packet.main.sent ∧ e.uid ≠ r.packet.main.demand := by
    rw [l.2.1,x.allTaken]
    exact fun e m _ _ => (l.2.2.2.2 e m).symm
  rw [Bool.eq_iff_iff,filing_iff,filing_iff]
  constructor
  · rintro ⟨c,a,b,p,u,_⟩
    exact ⟨c,a,b,p,u,fun _ m => by cases m⟩
  · rintro ⟨c,a,b,p,u,_⟩
    exact ⟨c,a,b,p,u,h⟩



def formal (r : Record) :=
  filings r && verified r.cover r.cover.secured (request r false) r.horizon

theorem formal_iff (r : Record) (g : Bool) :
    formal r = true ↔ filings r = true ∧
      Matches r.cover r.cover.secured (request r g) r.horizon := by
  rw [formal,Bool.and_eq_true,← verified_iff]
  rfl

def full (r : Record) (g : Bool) : Answer := (⟨r.cover.secured.units,0,0⟩,false,g)

theorem assess_exact {s r} (l : Aligned s r) (x : Exact s) (t : Before s r) (g : Bool) :
    assess r g = if formal r then some (full r g) else none := by
  have cl : clean r.cover r.cover.secured (request r g) r.history = true := by
    simp only [clean,whole_history l x t,Bool.and_eq_true,Trace.ordered_iff,
      List.all_eq_true,bne_iff_ne,and_assoc]
    refine ⟨l.2.2.1,fun y m => ⟨(l.2.2.2.2 y m).1,?_,(l.2.2.2.1 y m).2⟩⟩
    rw [← l.1]
    exact (l.2.2.2.1 y m).1
  have v : verified r.cover r.cover.secured (request r false) r.horizon =
      verified r.cover r.cover.secured (request r g) r.horizon := rfl
  simp only [assess,evaluated,formal,cl,v,Bool.and_true,atDemand l x t]
  cases filings r <;> cases verified r.cover r.cover.secured (request r g) r.horizon <;> rfl


theorem outcomes_exact {s r} (l : Aligned s r) (x : Exact s) (t : Before s r)
    (m : Purpose.Mode) :
    outcomes r m = if formal r then (goals m).map (full r) else [] := by
  unfold outcomes
  induction goals m with
  | nil => cases formal r <;> rfl
  | cons g gs ih => cases k : formal r <;> simp [List.filterMap,assess_exact l x t,k,ih]

theorem joint_formula (s r m) :
    joined s r m =
      if aligned s r && byCall s r && formal r then (goals m).map (full r) else [] := by
  rw [joined_eq]
  cases k : aligned s r && byCall s r with
  | false => rfl
  | true =>
    obtain ⟨l,x,t⟩ := (show Aligned s r ∧ Exact s ∧ Before s r by
      simpa only [Bool.and_eq_true,aligned_iff,byCall_iff] using k)
    simp [outcomes_exact l x t]




theorem strict_iff (s r m a d bad) :
    (a,d,bad) ∈ joined s r m ↔
    Aligned s r ∧ Exact s ∧ Before s r ∧ filings r = true ∧
    Matches r.cover r.cover.secured (request r bad) r.horizon ∧
    Accepts m bad ∧ a = ⟨r.cover.secured.units,0,0⟩ ∧ d = false := by
  rw [joint_formula]
  have mem : (a,d,bad) ∈ (goals m).map (full r) ↔
      Accepts m bad ∧ a = ⟨r.cover.secured.units,0,0⟩ ∧ d = false := by
    rw [List.mem_map,← goal_iff]
    constructor
    · rintro ⟨g,h,e⟩
      simp only [full,Prod.mk.injEq] at e
      exact ⟨e.2.2 ▸ h,e.1.symm,e.2.1.symm⟩
    · rintro ⟨h,rfl,rfl⟩
      exact ⟨bad,h,rfl⟩
  split <;> simp_all only [Bool.and_eq_true,aligned_iff,byCall_iff,formal_iff r bad,
    mem,List.not_mem_nil,← and_assoc]
  all_goals simp



theorem replace_parts {s r u v} (l : Aligned s r) (x : Exact s) (t : Before s r)
    (j : Aligned u v) (y : Exact u) (z : Before u v)
    (same : {r with history := []} = {v with history := []}) (m : Purpose.Mode) :
    joined s r m = joined u v m := by
  have f : formal r = formal v := by
    calc
      formal r = formal {r with history := []} := by
        unfold formal
        rw [filing_eq l x]
        rfl
      _ = formal {v with history := []} := congrArg formal same
      _ = formal v := by
        unfold formal
        rw [filing_eq j y]
        rfl
  have b : full r = full v := by
    have j1 := congrArg full same
    exact j1
  rw [joint_formula,joint_formula,(aligned_iff ..).mpr l,(aligned_iff ..).mpr j,
    (byCall_iff ..).mpr ⟨x,t⟩,(byCall_iff ..).mpr ⟨y,z⟩,f,b]



theorem from_one {r o e m a d bad} (p : Instalments.Policy)
    (h : (a,d,bad) ∈ one r o e m) :
    Aligned ⟨o,p,[e]⟩ r ∧ Exact ⟨o,p,[e]⟩ ∧ Before ⟨o,p,[e]⟩ r := by
  obtain ⟨b,hist,t,qual,g,out⟩ := (one_iff ..).mp h
  obtain ⟨_,goal,_,ev⟩ := (answer_iff ..).mp out
  have deal := qual.1.1.trans (congrArg Bond.deal b)
  have m1 : e.act ∈ beforeCall r.cover.secured (request r goal) r.history := by
    rw [hist,beforeCall,List.mem_filter]
    exact ⟨by simp,(Bool.and_eq_true ..).mpr ⟨(beq_iff_eq ..).mpr deal,t⟩⟩
  obtain ⟨uid,source,start⟩ := ((inspectPayments ..).mp ev).2.2.1 e.act m1
  have ne : e.act.time ≠ cut r := by
    change e.act.time.earlier (cut r) = true at t
    intro eq
    rw [eq] at t
    simp [Moment.earlier] at t
  refine ⟨⟨b,?_,(Trace.ordered_iff _).mp rfl,?_,?_⟩,
    (single_iff ..).mpr ⟨qual,g⟩,?_⟩
  · simp [Series.receipts,g,hist]
  · simpa [Live,Series.acts,b] using And.intro source start
  · simpa [Series.acts] using And.intro uid ne
  · simpa [Before,Series.acts] using t



theorem preserves_one (r o e m) (p : Instalments.Policy) :
    joined ⟨o,p,[e]⟩ r m = one r o e m := by
  rw [joined_eq]
  by_cases pos : (aligned ⟨o,p,[e]⟩ r && byCall ⟨o,p,[e]⟩ r) = true
  · rw [if_pos pos]
    obtain ⟨l,x,t⟩ := (show Aligned ⟨o,p,[e]⟩ r ∧ Exact ⟨o,p,[e]⟩ ∧
        Before ⟨o,p,[e]⟩ r by simpa only [Bool.and_eq_true,aligned_iff,byCall_iff] using pos)
    rw [one,if_pos]
    exact ⟨l.1,l.2.1.trans x.allTaken,t e.act (by simp [Series.acts]),
      (Quality.complete_iff ..).mpr ((single_iff ..).mp x)⟩
  · rw [if_neg pos]
    cases k : one r o e m with
    | nil => rfl
    | cons a as =>
      obtain ⟨acc,d,bad⟩ := a
      obtain ⟨l,x,t⟩ := from_one p (r := r) (o := o) (e := e) (m := m)
        (a := acc) (d := d) (bad := bad) (by rw [k]; simp)
      exact False.elim (pos ((Bool.and_eq_true ..).mpr
        ⟨(aligned_iff ..).mpr l,(byCall_iff ..).mpr ⟨x,t⟩⟩))

end Dogma.ConductParts
