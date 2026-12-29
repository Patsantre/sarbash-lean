import Dogma.TermsAcquiredConditions

set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired
open TermsAt

variable {α : Type} [DecidableEq α]



theorem inventory {f : Case} {xs : Sheet α} {info : Option (Edit α)}
    {v : Route} {a : Result α} {op : Option (Edit α)}
    (h : Text f xs info v a) (w : Instruction f xs info v op) :
    a.terms.other = roll f xs op ∧
    a.terms = readAt (contents a.acquired.current.b.creditor ((deliver f xs op).map Stop.save))
      a.acquired.current a.date := by
  obtain ⟨op',u,z⟩ := h.rows
  have eq : op' = op := Option.some.inj (((resolve_iff ..).mpr u).symm.trans
    ((resolve_iff ..).mpr w))
  subst op'
  have rows := ((roll_iff ..).mpr z).symm
  have keep : ((deliver f xs op).map Stop.save).filter
      (active f.move.next (identify f.initial) f.move.date) = (deliver f xs op).map Stop.save := by
    apply allSeen
    intro y m
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,_,l,rfl⟩ := (deliver_iff ..).mp k
    exact (active_iff ..).mpr ⟨l.1,rfl,l.2.2⟩
  have post := (preserved ((ledger_iff ..).mpr ⟨h.facts,h.shift⟩)).2.2.1
  have addr : identify a.acquired.current = identify f.initial := by rw [post]; rfl
  have who : a.acquired.current.b.creditor = f.move.next := by rw [post]
  refine ⟨rows,?_⟩
  rw [h.point,readAt,contents,who,addr,keep,List.map_map,post,← h.due]
  change a.terms = ⟨a.terms.due,roll f xs op⟩
  rw [← rows]




theorem sameTerms_iff {f : Case} {xs : Sheet α} {info : Option (Edit α)}
    {v : Route} {a : Result α} (h : Text f xs info v a) :
    a.terms = readAt (contents f.move.old (xs.map Stop.save)) a.prior.current f.move.date ↔
      v = .ordinary := by
  have old : readAt (contents f.move.old (xs.map Stop.save)) a.prior.current f.move.date =
      Terms.mk a.terms.due (former f xs) := by
    rw [(origin h.facts).2.2,h.due]; rfl
  rw [old]
  obtain ⟨op,w,k⟩ := h.rows
  cases op with
  | none =>
    have eq := ((roll_iff ..).mpr k).symm.trans (original ..)
    exact ⟨fun _ => w,fun _ => by rw [← eq]⟩
  | some e =>
    refine iff_of_false (fun g => ?_) w.2.1
    exact different w.2 (((roll_iff ..).mpr k).trans (congrArg Terms.other g))

def snapshot (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α)) :=
  (choose f xs r info).map fun (v,a) =>
    (v,a.prior.current.b.creditor,a.acquired.current.b.creditor,a.acquired.current.b.debtor,
     a.date,a.acquired.current.b.units,a.terms)



theorem snapshot_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (old buyer debtor : Person) (time : Moment) (n : Nat) (terms : Terms (Roll α)) :
    snapshot f xs r info = some (v,old,buyer,debtor,time,n,terms) ↔
    Established r v ∧ (∃ s, Facts f s) ∧
    old = f.move.old ∧ buyer = f.move.next ∧ debtor = f.initial.b.debtor ∧ time = f.move.date ∧
    0 < n ∧ (∃ paid, Received f.initial.b f.move.date f.payments paid ∧
      n + paid = f.initial.b.units) ∧ terms.due = f.initial.terms.due ∧
    ∃ op, Instruction f xs info v op ∧ Written f op xs terms.other := by
  unfold snapshot
  erw [Option.map_eq_some]
  constructor
  · rintro ⟨⟨w,a⟩,k,e⟩
    obtain ⟨c,t⟩ := (choose_iff ..).mp k
    have h := (ledger_iff ..).mpr ⟨t.facts,t.shift⟩
    have post := (preserved h).2.2.1
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    have p := (amount_iff h _).mp rfl
    exact ⟨c,⟨_,t.facts⟩,t.facts.same.2.2.2.1,by rw [post],by rw [post],
      t.point,p.1,p.2,t.due,t.rows⟩
  · rintro ⟨c,⟨s,g⟩,rfl,rfl,rfl,rfl,p,k,u,w⟩
    have h := (ledger_iff f s (successor s f.move)).mpr ⟨g,rfl⟩
    have post := (preserved h).2.2.1
    have amt := (amount_iff h n).mpr ⟨p,k⟩
    refine ⟨(v,⟨s,successor s f.move,f.move.date,terms⟩),
      (choose_iff ..).mpr ⟨c,⟨g,rfl,rfl,u,w⟩⟩,?_⟩
    simp only [Prod.mk.injEq,g.same.2.2.2.1,amt,post,true_and,and_true]
    rw [post] at amt
    exact amt


theorem sale (f : TermsAt.File) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (money : onMoney f.initial.b = true) (l : r.law = .no) (c : r.contract = .no) :
    choose (ofSale f) xs r info = (Stop.transfer f xs r).map (Route.ordinary,·) := by
  have path := (established_iff r .ordinary).mpr ⟨l,c⟩
  have general := (certain_iff r).mpr ⟨l,c⟩
  simp only [choose,path,Stop.transfer,decideAt,general,if_true,onRoute,
    sale_ledger f money,project]
  cases eq : TermsAt.ledger f with
  | none => rfl
  | some pair =>
    obtain ⟨s,z⟩ := pair
    have h : ledger (ofSale f) = some (s,z) := (sale_ledger f money).trans eq
    have addr : identify z.current = identify (ofSale f).initial := by
      rw [(preserved h).2.2.1]; rfl
    simp only [resolve,if_true,Option.bind,Option.map,original,readAt,addr]
    rfl



def quiet (f : Case) (t : Moment) :=
  t.through f.asOf &&
    f.payments.all (fun p => !p.time.through t || p.time.through f.move.date)

def Quiet (f : Case) (t : Moment) :=
  t.through f.asOf = true ∧
    ∀ p ∈ f.payments, p.time.through t = true → p.time.through f.move.date = true

theorem quiet_iff (f : Case) (t : Moment) : quiet f t = true ↔ Quiet f t := by
  have q (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
    cases x <;> simp
  simp only [quiet,Quiet,Bool.and_eq_true,List.all_eq_true,q]

def inspect (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  if quiet f t then (choose f xs r info).map fun (_,a) =>
    exercise (Stop.tryAt test) t d a
  else none

def Can (f : Case) (xs : Sheet α) (op : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :=
  d.byWhom = f.move.next ∧ d.against = f.initial.b.debtor ∧
  d.conduct = f.initial.b.conduct ∧ d.object = f.initial.b.object ∧
  (0 < d.quantity ∧ ∃ paid, Received f.initial.b f.move.date f.payments paid ∧
    d.quantity + paid = f.initial.b.units) ∧
  f.move.date.through t = true ∧ f.initial.terms.due.through t = true ∧
  ∀ x ∈ xs, Live f x → Stop.Effective x t → test (value op x) t = true

theorem exercise_iff {f : Case} {xs : Sheet α} {info : Option (Edit α)}
    {v : Route} {a : Result α} {op : Option (Edit α)}
    (h : Text f xs info v a) (w : Instruction f xs info v op)
    (test : α → Moment → Bool) (t : Moment) (d : Demand) :
    exercise (Stop.tryAt test) t d a = true ↔ Can f xs op test t d := by
  have k := (ledger_iff ..).mpr ⟨h.facts,h.shift⟩
  have post := (preserved k).2.2.1
  simp only [exercise,usable,Can,Bool.and_eq_true,h.point,h.due,(inventory h w).1,
    Bond.matches,beq_iff_eq,and_assoc,List.all_eq_true,← amount_iff k]
  rw [post]
  simp only [eq_comm (a := d.byWhom),eq_comm (a := d.against),
    eq_comm (a := d.conduct),eq_comm (a := d.object)]
  have trial (x : Clause α) :
      Stop.tryAt test ⟨value op x,x.stops⟩ t = true ↔
      (Stop.Effective x t → test (value op x) t = true) :=
    Stop.check_iff test {x with value := value op x} t
  repeat' (apply and_congr_right; intro _)
  constructor
  · intro ok x m g
    exact (trial x).mp (ok _ ((term_iff ..).mpr ⟨x,m,g,rfl⟩))
  · intro ok y m
    obtain ⟨x,q,g,rfl⟩ := (term_iff ..).mp m
    exact (trial x).mpr (ok x q g)



theorem inspect_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (test : α → Moment → Bool) (t : Moment) (d : Demand) (b : Bool) :
    inspect f xs r info test t d = some b ↔
    Quiet f t ∧ (∃ s, Facts f s) ∧ ∃ v op, Established r v ∧ Instruction f xs info v op ∧
      (b = true ↔ Can f xs op test t d) := by
  unfold inspect
  split
  · rename_i q
    erw [and_iff_right ((quiet_iff ..).mp q),Option.map_eq_some]
    constructor
    · rintro ⟨⟨v,a⟩,k,rfl⟩
      obtain ⟨c,h⟩ := (choose_iff ..).mp k
      obtain ⟨op,w,_⟩ := h.rows
      exact ⟨⟨_,h.facts⟩,v,op,c,w,exercise_iff h w test t d⟩
    · rintro ⟨⟨s,g⟩,v,op,c,w,u⟩
      let a : Result α := ⟨s,successor s f.move,f.move.date,⟨f.initial.terms.due,roll f xs op⟩⟩
      have h : Text f xs info v a := ⟨g,rfl,rfl,rfl,op,w,(roll_iff ..).mp rfl⟩
      exact ⟨(v,a),(choose_iff ..).mpr ⟨c,h⟩,
        Bool.eq_iff_iff.mpr ((exercise_iff h w test t d).trans u.symm)⟩
  · rename_i q
    exact iff_of_false (fun h => by cases h) (fun h => q ((quiet_iff ..).mpr h.1))

end Dogma.Cession.TermsAcquired
