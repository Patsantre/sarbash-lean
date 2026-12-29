import Dogma.SaleParts





set_option autoImplicit false
namespace Dogma.Sale.Parts
open Signed Titles

inductive Clause where
  | delivery
  | conclusion
  | retained (due : Moment)
  deriving Repr, DecidableEq


abbrev Register := List (Draft × Clause)

def row (f : File) (c : Clause) : Draft × Clause := (⟨f.signs.draft,f.s⟩,c)

def rows (f : File) (ds : Register) :=
  ds.filter (fun d => d.1.number == f.signs.draft)

def choose (f : File) (ds : Register) : Option Clause :=
  match rows f ds with
  | [(d,c)] => if d = (row f c).1 then some c else none
  | _ => none

theorem choose_iff (f ds c) : choose f ds = some c ↔ rows f ds = [row f c] := by
  cases h : rows f ds with
  | nil => simp [choose,h]
  | cons a xs =>
    cases a with
    | mk d b =>
      cases xs <;> simp [choose,h,row] <;> split <;> simp_all

def Handed (f : File) := ∃ x ∈ seen f, x.package = none
def PaidLot (f : File) (k : Key) := ∃ x ∈ seen f, x.package = some k

theorem positive (b : Bond) (t : Moment) (xs : List Ticket) :
    0 < volume b t (xs.map Ticket.act) ↔
    ∃ x ∈ xs, x.act.time.through t = true ∧ Qualifies b x.act := by
  induction xs with
  | nil => simp [volume]
  | cons a xs ih =>
    simp only [List.map,volume,List.mem_cons,or_and_right,exists_or,exists_eq_left,←ih]
    rw [←direct_iff]
    split
    · next h => exact iff_of_true (by have := ((direct_iff ..).mp h.2).2.2.2; omega) (.inl h)
    · next h => simp [h]

variable {f : File} {s : Stock} {r : Report}

theorem handed_iff (h : History f s r) : r.article.openAmount = 0 ↔ Handed f := by
  have g : (r.article.openAmount = 0) ↔
      0 < volume (transfer f.s) f.cut ((seen f).map Ticket.act) := by
    rw [←(balances h).1,balance,exhausted_iff]
    rfl
  rw [g,positive]
  have ok := h.2.2.2.2.2.2.1
  constructor
  · rintro ⟨x,m,_,q⟩
    rcases ok x m with ⟨u,_⟩ | ⟨_,_,v,_⟩
    · exact ⟨x,m,u⟩
    exact False.elim (no_double_use f.s _ ⟨(direct_iff ..).mpr q,(direct_iff ..).mpr v⟩)
  rintro ⟨x,m,e⟩
  rcases ok x m with ⟨_,q,_⟩ | ⟨_,a,_⟩
  · exact ⟨x,m,(List.mem_filter.mp m).2,q⟩
  simp [e] at a



def Passed (f : File) : Clause → Prop
  | .delivery => Handed f
  | .conclusion => f.s.concluded.through f.cut = true
  | .retained due => Handed f ∧ Received (fee f.s) due (deal f).events f.s.price

def passes (f : File) (r : Report) : Clause → Bool
  | .delivery => r.article.openAmount == 0
  | .conclusion => true
  | .retained due => r.article.openAmount == 0 &&
      volume (fee f.s) due (deal f).events == f.s.price

theorem passes_iff (h : History f s r) (c) : passes f r c = true ↔ Passed f c := by
  cases c with
  | delivery => exact (beq_iff_eq ..).trans (handed_iff h)
  | conclusion => exact iff_of_true rfl h.2.1.1.2.2.2.2.2.1
  | retained due => simp [passes,Passed,handed_iff h,received_iff]



def Known (f : File) (w : Reading) :=
  w = .successive ∨ seen f = [] ∨ (Handed f ∧ total (paid (seen f)) = f.s.price)

def known (f : File) (r : Report) (w : Reading) :=
  w == .successive || decide (seen f = []) ||
    (r.article.openAmount == 0 && r.payment.openAmount == 0)

theorem known_iff (h : History f s r) (w) : known f r w = true ↔ Known f w := by
  simp [known,Known,handed_iff h,(accounting h).2.2.2.2.1,or_assoc]

def owners (f : File) (r : Report) (c : Clause) (w : Reading) (k : Key) : Option Owners :=
  if known f r w then some ⟨f.s.thing,if passes f r c then f.s.buyer else f.s.seller,
    k,if (seen f).any (fun x => x.package == some k) then f.s.seller else f.s.buyer⟩
  else none

def Position (f : File) (c : Clause) (w : Reading) (k : Key) (o : Option Owners) :=
  (¬Known f w ∧ o = none) ∨
  (Known f w ∧ ∃ a b, o = some ⟨f.s.thing,a,k,b⟩ ∧
    ((Passed f c ∧ a = f.s.buyer) ∨ (¬Passed f c ∧ a = f.s.seller)) ∧
    ((PaidLot f k ∧ b = f.s.seller) ∨ (¬PaidLot f k ∧ b = f.s.buyer)))

theorem money_iff (f k) :
    (seen f).any (fun x => x.package == some k) = true ↔ PaidLot f k := by
  simp [PaidLot,List.any_eq_true]

theorem owners_iff (h : History f s r) (c w k o) :
    owners f r c w k = o ↔ Position f c w k o := by
  simp only [owners,Position,←known_iff h,←passes_iff h,←money_iff]
  cases known f r w <;> cases passes f r c <;>
    cases (seen f).any (fun x => x.package == some k) <;> simp [eq_comm]

def render (f : File) (r : Report) (c : Clause) (w : Reading) (k : Key) : View :=
  ⟨owners f r c w k,claim (transfer f.s) r.article,claim (fee f.s) r.payment,seen f⟩



def answer (f : File) (s : Stock) (ds : Register) (w : Reading) (k : Key) : Option View :=
  if k ∈ (lots f s).map Prod.fst then do
    let r ← Parts.inspect f s
    let c ← choose f ds
    return render f r c w k
  else none

def Describes (f : File) (c : Clause) (w : Reading) (k : Key) (v : View) :=
  Position f c w k v.owners ∧ v.records = seen f ∧
  (∀ q, v.goods = some q ↔ Outstanding.Current (transfer f.s) f.cut (deal f).events q) ∧
  (∀ q, v.money = some q ↔ Outstanding.Current (fee f.s) f.cut (deal f).events q)

theorem option_ext {α : Type} {a b : Option α}
    (h : ∀ q, a = some q ↔ b = some q) : a = b := by
  cases a with
  | some x => exact ((h x).mp rfl).symm
  | none =>
    cases b with
    | none => rfl
    | some y => exact (h y).mpr rfl

theorem render_iff (h : History f s r) (c w k v) :
    render f r c w k = v ↔ Describes f c w k v := by
  constructor
  · rintro rfl
    exact ⟨(owners_iff h ..).mp rfl,rfl,fun q => (Parts.current h q).1,
      fun q => (Parts.current h q).2⟩
  · rintro ⟨own,rec,g,m⟩
    have a := option_ext fun q => ((Parts.current h q).1).trans (g q).symm
    have b := option_ext fun q => ((Parts.current h q).2).trans (m q).symm
    rw [render,(owners_iff h ..).mpr own,a,b,←rec]

theorem answer_iff (f s ds w k v) : Parts.answer f s ds w k = some v ↔
    k ∈ (lots f s).map Prod.fst ∧ ∃ r c, History f s r ∧
      rows f ds = [row f c] ∧ Describes f c w k v := by
  simp only [answer,←Parts.inspect_iff,←choose_iff]
  split
  · next reg =>
    cases e : Parts.inspect f s with
    | none => simp [reg,bind,Option.bind]
    | some a =>
      cases choose f ds with
      | none => simp [reg,bind,Option.bind]
      | some c => simp [reg,bind,Option.bind,pure,render_iff ((Parts.inspect_iff ..).mp e)]
  · next bad => simp [bad]



theorem concrete {ds w k v o c}
    (ok : Parts.answer f s ds w k = some v) (doc : choose f ds = some c)
    (a : v.owners = some o) :
    o.thing = f.s.thing ∧ o.bag = k ∧
    (o.holder = f.s.buyer ↔ Passed f c) ∧
    (o.payee = f.s.seller ↔
      ∃ x ∈ f.log, x.act.time.through f.cut = true ∧ x.package = some k ∧
        Qualifies (fee f.s) x.act ∧ (k,x.act.what.units) ∈ lots f s) := by
  obtain ⟨_,_,d,h,sel,pos,_⟩ := (Parts.answer_iff ..).mp ok
  cases Option.some.inj (doc.symm.trans ((choose_iff ..).mpr sel))
  have diff := (obligations h).2.2.1
  have receipt : PaidLot f k ↔
      ∃ x ∈ f.log, x.act.time.through f.cut = true ∧ x.package = some k ∧
        Qualifies (fee f.s) x.act ∧ (k,x.act.what.units) ∈ lots f s := by
    constructor
    · rintro ⟨x,m,p⟩
      obtain ⟨i,t⟩ := List.mem_filter.mp m
      rcases h.2.2.2.2.2.2.1 x m with ⟨e,_⟩ | ⟨j,e,q,l⟩
      · simp [p] at e
      cases Option.some.inj (e.symm.trans p)
      exact ⟨x,i,t,e,q,l⟩
    · rintro ⟨x,i,t,p,_⟩
      exact ⟨x,List.mem_filter.mpr ⟨i,t⟩,p⟩
  rw [←receipt]
  rcases pos with ⟨_,b⟩ | ⟨_,u,z,b,g,m⟩
  · simp [a] at b
  cases Option.some.inj (a.symm.trans b)
  refine ⟨rfl,rfl,?_,?_⟩
  · rcases g with ⟨yes,rfl⟩ | ⟨no,rfl⟩
    · exact iff_of_true rfl yes
    · exact iff_of_false diff no
  · rcases m with ⟨yes,rfl⟩ | ⟨no,rfl⟩
    · exact iff_of_true rfl yes
    · exact iff_of_false (Ne.symm diff) no


def asOf (f : File) (t : Moment) : File := {f with cut := t}

theorem earlierSeen (f : File) (t : Moment) (le : t.through f.cut = true) :
    seen (asOf f t) = (seen f).filter (fun x => x.act.time.through t) := by
  unfold seen asOf
  dsimp only
  induction f.log with
  | nil => rfl
  | cons x xs ih =>
    have step : x.act.time.through t = true → x.act.time.through f.cut = true := by
      simp only [Moment.through_iff] at le ⊢
      omega
    cases e : x.act.time.through t <;> cases b : x.act.time.through f.cut <;>
      simp [e,b,List.filter,ih] at *

theorem earlierActs (f : File) (t : Moment) (le : t.through f.cut = true) :
    (deal (asOf f t)).events = (deal f).events.filter (fun a => a.time.through t) := by
  simp only [deal,earlierSeen f t le]
  induction seen f with
  | nil => rfl
  | cons x xs ih =>
    cases e : x.act.time.through t <;> simp [List.filter,e,ih]

theorem earlierKeys (xs : List Ticket) (p : Ticket → Bool)
    (u : EventKeys.Unique ((paid xs).map Prod.fst)) :
    EventKeys.Unique ((paid (xs.filter p)).map Prod.fst) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases e : x.package with
    | none =>
      simp only [paid,e] at u
      cases a : p x <;> simp [List.filter,a,paid,e,ih u]
    | some k =>
      simp only [paid,e,List.map] at u
      cases u with
      | add fresh rest =>
        cases a : p x with
        | false => simpa [List.filter,a] using ih rest
        | true =>
          simp only [List.filter,a,if_true,paid,e,List.map]
          refine .add (fun m => fresh ?_) (ih rest)
          obtain ⟨⟨j,n⟩,mem,id⟩ := List.mem_map.mp m
          obtain ⟨y,b,c,d⟩ := (inPaid ..).mp mem
          exact List.mem_map.mpr ⟨(j,n),(inPaid ..).mpr
            ⟨y,(List.mem_filter.mp b).1,c,d⟩,id⟩

theorem earlierBalance (f : File) (t : Moment) (le : t.through f.cut = true) (b : Bond) :
    balance b t (deal (asOf f t)).events = balance b t (deal f).events := by
  rw [earlierActs f t le,balance,balance]
  congr 1
  induction (deal f).events with
  | nil => rfl
  | cons a xs ih =>
    cases e : a.time.through t <;> simp [List.filter,e,volume,ih]

theorem earlierHistory (h : History f s r) (t : Moment)
    (fromStart : f.s.concluded.through t = true) (le : t.through f.cut = true) :
    ∃ z, History (asOf f t) s z ∧
      z.article = balance (transfer f.s) t (deal f).events ∧
      z.payment = balance (fee f.s) t (deal f).events ∧
      r.article.openAmount ≤ z.article.openAmount ∧
      r.payment.openAmount ≤ z.payment.openAmount := by
  obtain ⟨a,b,d,e,p,_,order,times⟩ := h.2.1.1
  obtain ⟨o,m,u,pos,valid,gx,px,distinct⟩ := h.2.2
  have scope : InScope (deal (asOf f t)) := by
    refine ⟨a,b,d,e,p,fromStart,?_,?_⟩
    · rw [earlierActs f t le]
      exact Trace.ordered_subset order _
    · rw [earlierActs f t le]
      exact fun x hx => times x (List.mem_filter.mp hx).1
  have lower (b : Bond) (x : Account) (eq : balance b f.cut (deal f).events = x)
      (n : x.extra = 0) : (balance b t (deal f).events).extra = 0 := by
    have dec := cut_monotone b (deal f).events t f.cut le
    simp only [←eq,balance,settle] at n
    simp only [balance,settle]
    omega
  obtain ⟨bg,bp⟩ := balances h
  let ga := balance (transfer f.s) t (deal f).events
  let pa := balance (fee f.s) t (deal f).events
  let z : Report := ⟨ga,pa,if ga.openAmount == 0 then f.s.buyer else f.s.seller,pa.credited⟩
  have sale : run (deal (asOf f t)) = some z := by
    rw [run,if_pos ((admission ..).mpr scope)]
    let key := deal (asOf f t)
    have g : balance (transfer key.terms) key.atTime key.events = ga :=
      earlierBalance f t le _
    have q : balance (fee key.terms) key.atTime key.events = pa :=
      earlierBalance f t le _
    simp only [g,q]
    rfl
  refine ⟨z,⟨h.1,(sale_iff ..).mp sale,o,m,u,pos,?_,lower _ _ bg gx,lower _ _ bp px,?_⟩,
    rfl,rfl,?_,?_⟩
  · rw [earlierSeen f t le]
    exact fun x hx => valid x (List.mem_filter.mp hx).1
  · rw [earlierSeen f t le]
    exact earlierKeys _ _ distinct
  · rw [←bg]
    exact decreasing _ _ _ _ le
  · rw [←bp]
    exact decreasing _ _ _ _ le

theorem everyCut (h : History f s r) (t : Moment)
    (fromStart : f.s.concluded.through t = true) (le : t.through f.cut = true)
    {ds c} (doc : choose f ds = some c) (w : Reading) {k}
    (key : k ∈ (lots f s).map Prod.fst) :
    ∃ v, Parts.answer (asOf f t) s ds w k = some v ∧ Describes (asOf f t) c w k v := by
  obtain ⟨z,a,_⟩ := earlierHistory h t fromStart le
  have spec := (render_iff a c w k _).mp rfl
  exact ⟨_,(Parts.answer_iff ..).mpr
    ⟨key,z,c,a,(choose_iff ..).mp doc,spec⟩,spec⟩

end Dogma.Sale.Parts
