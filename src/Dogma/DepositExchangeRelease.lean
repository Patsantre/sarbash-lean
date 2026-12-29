import Dogma.DepositExchange




set_option autoImplicit false
namespace Dogma.Deposit.ExchangePlan

inductive Rule where
  | recall
  | protect
  deriving Repr, DecidableEq

variable (x : Plan) (t : Moment)


def gate (r : Rule) (ys : Tape) : Payee → Bool
  | .seller => !x.ended t && permits x.file ys
  | .buyer => r == .recall || !permits x.file ys

def Gate (r : Rule) (ys : Tape) : Payee → Prop
  | .seller => ¬Exited x t ∧ Met x.terms ys
  | .buyer => r = .recall ∨ ¬Met x.terms ys

theorem gate_iff (h : Facts x t) (r : Rule) (ys : Tape) (k : Payee) :
    gate x t r ys k = true ↔ Gate x t r ys k := by
  cases k <;> simp [gate,Gate,← condition x t h,← ended_iff]



def mayAsk (k : Payee) :=
  observe x t == some .held && gate x t .recall (x.seen t) k

def ready (r : Rule) (k : Payee) :=
  observe x t == some .held && gate x t r (x.seen t) k && Actual.applied (x.seen t) k

def Holding := Facts x t ∧ payments (x.seen t) = []

theorem mayAsk_iff (k : Payee) :
    mayAsk x t k = true ↔ Holding x t ∧ Gate x t .recall (x.seen t) k := by
  simp only [mayAsk,Bool.and_eq_true,beq_iff_eq,held_iff,Holding]
  exact and_congr_right fun h => gate_iff x t h.1 _ _ _

theorem ready_iff (r : Rule) (k : Payee) :
    ready x t r k = true ↔ Holding x t ∧ Gate x t r (x.seen t) k ∧
      Actual.Applied (x.seen t) k := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,held_iff,Actual.applied_iff,and_assoc,Holding]
  exact and_congr_right fun h => and_congr_right fun _ => and_congr_left' (gate_iff x t h _ _ _)

theorem holder_iff : mayAsk x t .buyer = true ↔ Holding x t := by
  simp [mayAsk_iff,Gate]



def admissible (r : Rule) : Phase → Bool
  | .held => true
  | .out k => (payments (x.seen t)).any fun e =>
      let ys := prior (x.seen t) e
      gate x t r ys k && Actual.applied ys k

def audit (r : Rule) := (observe x t).filter (admissible x t r)

theorem filter_iff (r : Rule) (p : Phase) :
    audit x t r = some p ↔ observe x t = some p ∧ admissible x t r p = true := by
  unfold audit
  cases observe x t with
  | none => simp [Option.filter]
  | some q =>
    by_cases h : q = p
    · subst q; simp [Option.filter]
    · cases g : admissible x t r q <;> simp [Option.filter,h,g]

theorem kept_iff (r : Rule) :
    audit x t r = some .held ↔ Holding x t := by
  simp [filter_iff,held_iff,admissible,Holding]

theorem audit_iff (r : Rule) (k : Payee) :
    audit x t r = some (.out k) ↔ Facts x t ∧
      ∃ e, Paid x t k e ∧ Gate x t r (prior (x.seen t) e) k ∧
        Actual.Applied (prior (x.seen t) e) k := by
  rw [filter_iff,observed_iff]
  have rule (h : Facts x t) (e : Step) (a : Paid x t k e) :
      admissible x t r (.out k) = true ↔
      Gate x t r (prior (x.seen t) e) k ∧ Actual.Applied (prior (x.seen t) e) k := by
    simp [admissible,a.2.1,gate_iff x t h,Actual.applied_iff]
  constructor
  · rintro ⟨⟨h,e,a⟩,u⟩
    exact ⟨h,e,a,(rule h e a).mp u⟩
  · rintro ⟨h,e,a,u⟩
    exact ⟨⟨h,e,a⟩,(rule h e a).mpr u⟩


theorem seller_iff (r : Rule) :
    audit x t r = some (.out .seller) ↔ Facts x t ∧
      ∃ e, Paid x t .seller e ∧ ¬Exited x t ∧
      (∃ a ∈ x.seen t, a.time.earlier e.time = true ∧ a.what.move = x.terms.event) ∧
      (∃ b ∈ x.seen t, b.time.earlier e.time = true ∧ b.what.move = .arrives) := by
  simp [audit_iff,Gate,Met,Actual.Applied,prior,List.mem_filter,and_assoc]

theorem buyer_iff (r : Rule) :
    audit x t r = some (.out .buyer) ↔ Facts x t ∧
      ∃ e, Paid x t .buyer e ∧
        (r = .recall ∨ ¬∃ a ∈ x.seen t, a.time.earlier e.time = true ∧
          a.what.move = x.terms.event) ∧
        ∃ b ∈ x.seen t, b.time.earlier e.time = true ∧ ∃ key, b.what.move = .request key := by
  simp only [audit_iff,Gate,Met,Actual.Applied,prior,List.mem_filter,and_assoc]

theorem no_dual_plan (u : Moment) (r s : Rule)
    (buyer : audit x t r = some (.out .buyer))
    (seller : audit x u s = some (.out .seller)) : False := by
  have h := no_double x t u _ _ ((filter_iff ..).mp buyer).1 ((filter_iff ..).mp seller).1
  cases h


theorem authorizes_iff (h : Facts x t) (k : Payee) (e : Step)
    (p : Paid x t k e) :
    (Gate x t .recall (prior (x.seen t) e) k ∧ Actual.Applied (prior (x.seen t) e) k) ↔
    (authorizes x.file (x.seen t) e = true ∧ (k = .buyer ∨ ¬Exited x t)) := by
  have payment := p.2.2.1
  cases k with
  | buyer =>
    rw [request_iff _ _ _ _ _ payment]
    simp [Gate,Actual.Applied,prior,List.mem_filter,and_assoc]
  | seller =>
    simp [authorizes,payment,condition x t h,Gate,Actual.Applied,has_iff,and_assoc,
      and_left_comm,and_comm]

theorem recall_iff (k : Payee) :
    audit x t .recall = some (.out k) ↔
      Facts x t ∧ Accounted x.file x.deposit x.tape t (.out k) ∧
        (k = .buyer ∨ ¬Exited x t) := by
  rw [audit_iff]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨e,a,g⟩
    obtain ⟨u,v⟩ := (authorizes_iff x t h k e a).mp g
    exact ⟨⟨⟨.inr h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1,e,a.2.1,⟨_,_,a.2.2.1⟩,u⟩,v⟩
  · rintro ⟨⟨_,_,e,m,⟨o,n,p⟩,u⟩,v⟩
    have a := full_payment x t h k e o n m p
    exact ⟨e,a,(authorizes_iff x t h k e a).mpr ⟨u,v⟩⟩

theorem sale_iff (s : Sale) (c : x.terms = .sale s) (p : Phase) :
    audit x t .recall = some p ↔ Facts x t ∧ saleCheck x.file x.deposit x.tape t s = some p := by
  rw [saleCheck_iff]
  have info (h : Facts x t) := h.2.2.2.2
  unfold Concordant at info
  simp only [c] at info
  cases p with
  | held =>
    rw [kept_iff]
    unfold Holding
    apply and_congr_right
    intro h
    have a := info h
    exact ⟨fun m => ⟨a.2.2,a.1,⟨⟨.inr h.1,h.2.1,h.2.2.1⟩,h.2.2.2.1,m⟩,.inl (by decide)⟩,
      fun w => w.2.2.1.2.2⟩
  | out k =>
    rw [recall_iff]
    apply and_congr_right
    intro h
    have a := info h
    cases k <;> simp [a.1,a.2.2,← ended_iff,Plan.ended,c]

theorem act_iff (key : Key) (c : x.terms = .act key) (k : Payee) :
    audit x t .recall = some (.out k) ↔
      Facts x t ∧ check x.file x.deposit x.tape t = some (.out k) := by
  simp [recall_iff,check_iff,Exited,c]



def requests : List (Key × Moment × Bool) :=
  if sound x t then
    ((x.seen t).filter fun a => asked a.what.move).map fun a =>
      (a.uid,a.time,permits x.file (prior (x.seen t) a))
  else []

theorem requests_iff (id : Key) (date : Moment) (done : Bool) :
    (id,date,done) ∈ requests x t ↔ Facts x t ∧
    ∃ a ∈ x.seen t, a.uid = id ∧ a.time = date ∧
      (∃ b ∈ x.seen t, b.what.move = .sent ∧ a.what.move = .request b.uid ∧
        b.time.earlier date = true) ∧
      (done = true ↔ ∃ v ∈ x.seen t, v.time.earlier date = true ∧ v.what.move = x.terms.event) := by
  by_cases h : Facts x t
  · have checkFlag (a : Step) :
        permits x.file (prior (x.seen t) a) = done ↔
        (done = true ↔ ∃ v ∈ x.seen t, v.time.earlier a.time = true ∧ v.what.move = x.terms.event) := by
      have eq (p q : Bool) : p = q ↔ (q = true ↔ p = true) := by cases p <;> cases q <;> decide
      rw [eq,condition x t h]
      simp [Met,prior,List.mem_filter,and_assoc]
    have askedKey (m : Move) : asked m = true ↔ ∃ k, m = .request k := by
      cases m <;> simp [asked]
    simp only [requests,(sound_iff ..).mpr h,if_true,h,true_and,List.mem_map,List.mem_filter,
      Prod.mk.injEq,checkFlag,askedKey]
    constructor
    · rintro ⟨a,⟨m,k,w⟩,rfl,rfl,q⟩
      have req := (h.2.2.2.1.2 a m).2.2.2.2.2.2
      simp only [w] at req
      obtain ⟨b,n,i,j,p⟩ := req
      exact ⟨a,m,rfl,rfl,⟨b,n,p,by rw [j,w],i⟩,q⟩
    · rintro ⟨a,m,rfl,rfl,⟨b,_,_,w,_⟩,q⟩
      exact ⟨a,⟨m,b.uid,w⟩,rfl,rfl,q⟩
  · simp [requests,sound_iff,h]



theorem divergence (back : audit x t .recall = some (.out .buyer)) :
    audit x t .protect ≠ some (.out .buyer) ↔
      ∃ e ∈ payments (x.seen t), Met x.terms (prior (x.seen t) e) := by
  obtain ⟨h,e,p,_,q⟩ := (audit_iff ..).mp back
  simp [p.2.1]
  constructor
  · intro no
    cases done : permits x.file (prior (x.seen t) e) with
    | true => exact (condition x t h _).mp done
    | false =>
      have a : ¬Met x.terms (prior (x.seen t) e) := by rw [← condition x t h,done]; decide
      exact False.elim (no ((audit_iff ..).mpr ⟨h,e,p,.inr a,q⟩))
  · intro met ok
    obtain ⟨_,b,j,g,_⟩ := (audit_iff ..).mp ok
    have same : e = b := by simpa using p.2.1.symm.trans j.2.1
    subst b
    exact (g.resolve_left (by decide)) met


theorem demand_again (h : Facts x t) (s : Sale) (c : x.terms = .sale s) (blocked : Bool) :
    (∃ z, Returned.strict x.file x.deposit x.tape t s blocked = some z ∧ z.canDemand = true) ↔
    audit x t .recall = some (.out .buyer) ∧ ¬Exited x t ∧
    audit x t .protect ≠ some (.out .buyer) ∧ blocked = false := by
  have eq : audit x t .recall = some (.out .buyer) ↔
      Accounted x.file x.deposit x.tape t (.out .buyer) := by simp [recall_iff,h]
  have info := h.2.2.2.2
  simp only [Concordant,c] at info
  rw [Returned.again,← eq, and_iff_right info.2.1,and_iff_right info.2.2,and_iff_right info.1]
  apply and_congr_right
  intro back
  rw [divergence x t back]
  simp [← ended_iff,Plan.ended,c,Met,Terms.event,prior,List.mem_filter,Plan.seen,and_assoc]

end Dogma.Deposit.ExchangePlan
