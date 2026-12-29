import Dogma.WindupPropertyClosing





set_option autoImplicit false
namespace Dogma.Windup.Disposal

structure Lot where
  id : Key
  owner : Person
  title : Evidence
  free : Evidence

structure Grant where
  registry : Key
  deal : Deal
  key : Key
  item : Key
  who : Person
  since : Moment
  approved : Evidence

structure Inventory where
  file : File
  members : List Person
  lots : List Lot
  grants : List Grant
  complete : Evidence

def ids (p : Inventory) := p.lots.map Lot.id

def claim (p : Inventory) (g : Grant) : Bond :=
  ⟨g.key,g.deal,g.registry,.corporate,p.file.entry.entity,g.who,.doAct,.thing g.item,1⟩

def authorized (p : Inventory) (g : Grant) :=
  g.registry == p.file.entry.id && g.approved == .yes &&
    g.since.earlier p.file.entry.when && decide (g.item ∈ ids p) &&
    g.who != p.file.entry.entity && decide (g.who ∈ p.members) &&
    decide ((g.deal,g.key) ∉ debts p.file)

def Authorized (p : Inventory) (g : Grant) :=
  g.registry = p.file.entry.id ∧ g.approved = .yes ∧
    g.since.earlier p.file.entry.when = true ∧ g.item ∈ ids p ∧
    g.who ≠ p.file.entry.entity ∧ g.who ∈ p.members ∧ (g.deal,g.key) ∉ debts p.file

def release (p : Inventory) :=
  ready p.file && p.complete == .yes && Many.distinct (ids p) &&
    (p.lots.all fun v =>
      v.owner == p.file.entry.entity && v.title == .yes && v.free == .yes) &&
    Many.distinct (p.grants.map Grant.item) && p.grants.all (authorized p)

def Available (p : Inventory) :=
  Ready p.file ∧ p.complete = .yes ∧ Many.Distinct (ids p) ∧
    (∀ v ∈ p.lots, v.owner = p.file.entry.entity ∧ v.title = .yes ∧ v.free = .yes) ∧
    Many.Distinct (p.grants.map Grant.item) ∧ ∀ g ∈ p.grants, Authorized p g

theorem release_iff (p) : release p = true ↔ Available p := by
  simp only [release,Available,Bool.and_eq_true,ready_iff,beq_iff_eq,Many.distinct_iff,
    List.all_eq_true,authorized,Authorized,bne_iff_ne,decide_eq_true_eq,and_assoc]



def timely (f : File) (t : Moment) :=
  t.earlier f.entry.when && (payments f).all (fun x => x.time.earlier t) &&
    (f.shifts.all fun a => a.law.validFrom.through t) &&
    f.funds.all fun r => r.acts.all fun x =>
      !(Fund.capital r.plan).direct x || x.time.earlier t

def Window (f : File) (t : Moment) :=
  t.earlier f.entry.when = true ∧
    (∀ q ∈ books f, ∀ x ∈ q.settled, x.time.earlier t = true) ∧
    (∀ a ∈ f.shifts, a.law.validFrom.through t = true) ∧
    ∀ r ∈ f.funds, ∀ x ∈ r.acts, Qualifies (Fund.capital r.plan) x → x.time.earlier t = true

theorem timely_iff (f t) : timely f t = true ↔ Window f t := by
  have pay : (∀ x ∈ payments f, x.time.earlier t = true) ↔
      ∀ q ∈ books f, ∀ x ∈ q.settled, x.time.earlier t = true := by
    constructor
    · exact fun h q u x v => h x (Joint.collect.mpr ⟨q,u,v⟩)
    · intro h x u
      obtain ⟨q,a,b⟩ := Joint.collect.mp u
      exact h q a x b
  have cap (r : Series) (x : Act) :
      (!(Fund.capital r.plan).direct x || x.time.earlier t) = true ↔
      (Qualifies (Fund.capital r.plan) x → x.time.earlier t = true) := by
    rw [←direct_iff]
    cases (Fund.capital r.plan).direct x <;> simp
  simp only [timely,Window,Bool.and_eq_true,List.all_eq_true,cap,pay,and_assoc]


def rights (p : Inventory) (t : Moment) : Option (List Bond) :=
  if release p && timely p.file t then
    some (Joint.run p.grants (fun g => g.since.through t) (claim p))
  else none

def Entitled (p : Inventory) (t : Moment) (b : Bond) :=
  Available p ∧ Window p.file t ∧
    ∃ g ∈ p.grants, g.since.through t = true ∧ claim p g = b

theorem rights_iff (p t b) :
    (∃ bs, rights p t = some bs ∧ b ∈ bs) ↔ Entitled p t b := by
  unfold rights
  split
  · rename_i h
    obtain ⟨a,w⟩ := Bool.and_eq_true _ _ |>.mp h
    simp only [Entitled,(release_iff ..).mp a,(timely_iff ..).mp w,true_and,
      Option.some.injEq]
    constructor
    · rintro ⟨_,rfl,m⟩
      simpa only [Joint.run,List.mem_map,List.mem_filter,and_assoc] using m
    · intro m
      refine ⟨_,rfl,?_⟩
      simpa only [Joint.run,List.mem_map,List.mem_filter,and_assoc] using m
  · rename_i h
    simp only [Bool.and_eq_true,release_iff,timely_iff] at h
    constructor
    · rintro ⟨_,e,_⟩; cases e
    · exact fun ⟨a,w,_⟩ => (h ⟨a,w⟩).elim

theorem title {p t b} (h : Entitled p t b) :
    b.debtor = p.file.entry.entity ∧ b.creditor ∈ p.members ∧ b.creditor ≠ b.debtor ∧
    b.basis = .corporate ∧ b.units = 1 ∧
    ∃ v ∈ p.lots, b.object = .thing v.id ∧ v.owner = b.debtor ∧
      v.title = .yes ∧ v.free = .yes := by
  obtain ⟨a,_,g,u,_,rfl⟩ := h
  obtain ⟨_,_,_,m,d,k,_⟩ := a.2.2.2.2.2 g u
  obtain ⟨v,hv,e⟩ := List.mem_map.mp m
  exact ⟨rfl,k,d,rfl,rfl,v,hv,congrArg Object.thing e.symm,a.2.2.2.1 v hv⟩



def proper (p : Inventory) (x : Act) :=
  timely p.file x.time &&
    match x.what.object with
    | .money k => k == p.file.currency && x.what.giver == p.file.entry.entity &&
        x.what.recipient != p.file.entry.entity && decide (x.what.recipient ∈ p.members) &&
        decide (0 < x.what.units) && decide ((x.deal,x.what.forKey) ∉ debts p.file)
    | .thing _ => x.what.units == 1 &&
        p.grants.any fun g => g.since.through x.time && (claim p g).direct x
    | _ => false

def Cash (p : Inventory) (x : Act) :=
  x.what.object = .money p.file.currency ∧ x.what.giver = p.file.entry.entity ∧
    x.what.recipient ≠ p.file.entry.entity ∧ x.what.recipient ∈ p.members ∧
    0 < x.what.units ∧ (x.deal,x.what.forKey) ∉ debts p.file

def InKind (p : Inventory) (x : Act) :=
  x.what.units = 1 ∧ ∃ b, Entitled p x.time b ∧ Qualifies b x

def Proper (p : Inventory) (x : Act) :=
  Window p.file x.time ∧ (Cash p x ∨ InKind p x)

theorem proper_iff (p x) (a : Available p) : proper p x = true ↔ Proper p x := by
  have k (w : Window p.file x.time) :
      InKind p x ↔ x.what.units = 1 ∧
        ∃ g ∈ p.grants, g.since.through x.time = true ∧ Qualifies (claim p g) x := by
    constructor
    · rintro ⟨n,_,⟨_,_,g,m,s,rfl⟩,q⟩
      exact ⟨n,g,m,s,q⟩
    · rintro ⟨n,g,m,s,q⟩
      exact ⟨n,_,⟨a,w,g,m,s,rfl⟩,q⟩
  have only (g : Grant) (h : Qualifies (claim p g) x) : x.what.object = .thing g.item :=
    h.2.2.1.2.2.2.1.symm
  simp only [proper,Proper,Bool.and_eq_true,timely_iff]
  apply and_congr_right
  intro w
  rw [k w]
  cases e : x.what.object with
  | thing i =>
    simp [e,Cash,List.any_eq_true,direct_iff]
  | _ =>
    have no (g) : ¬Qualifies (claim p g) x := by
      intro h
      have u := only g h
      rw [e] at u
      contradiction
    simp [e,Cash,no,and_assoc]

end Dogma.Windup.Disposal
