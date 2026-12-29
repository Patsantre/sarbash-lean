import Dogma.ReturnAnchorLink




set_option autoImplicit false
namespace Dogma.ReturnAnchor

inductive Finding where
  | discharged
  | unlinked
  | propertyOpen
  | outsideProperty
  | needsTitle
  | unmeasured
  | covered (units : Nat)
  deriving Repr, DecidableEq

def comparable (f : File) (p : Pledge) :=
  match p.limit with
  | .unlimited => true
  | .upTo u _ => u == Object.right f.right
  | .unspecified => false

def SameUnit (f : File) (p : Pledge) : Prop :=
  p.limit = .unlimited ∨ ∃ c, p.limit = .upTo (.right f.right) c

theorem comparable_iff (f p) : comparable f p = true ↔ SameUnit f p := by
  cases h : p.limit <;> simp [comparable,SameUnit,h]

def Within (p : Pledge) (a : Account) (n : Nat) : Prop :=
  n ≤ a.openAmount ∧ (∀ m, p.limit.cap = some m → n ≤ m) ∧
    (n = a.openAmount ∨ p.limit.cap = some n)

private theorem within_iff (p a n) :
    p.limit.cap.elim a.openAmount (min a.openAmount) = n ↔ Within p a n := by
  cases h : p.limit.cap <;> simp [Within,h,Option.elim] <;> omega



def resolve (v : Rule) (f : File) (p : Pledge) (property : Option Bool) (a : Account) :=
  if a.openAmount = 0 then Finding.discharged
  else if linked v f p then
    match property with
    | none => .propertyOpen
    | some false => .outsideProperty
    | some true =>
      if signed p f.book.second then
        if comparable f p then .covered (p.limit.cap.elim a.openAmount (min a.openAmount))
        else .unmeasured
      else .needsTitle
  else .unlinked

def Meaning (v : Rule) (f : File) (p : Pledge) (q : Option Bool) (a : Account) :
    Finding → Prop
  | .discharged => a.openAmount = 0
  | .unlinked => 0 < a.openAmount ∧ ¬Link v f p
  | .propertyOpen => 0 < a.openAmount ∧ Link v f p ∧ q = none
  | .outsideProperty => 0 < a.openAmount ∧ Link v f p ∧ q = some false
  | .needsTitle => 0 < a.openAmount ∧ Link v f p ∧ q = some true ∧ ¬BoundTo p f.book.second
  | .unmeasured => 0 < a.openAmount ∧ Link v f p ∧ q = some true ∧
      BoundTo p f.book.second ∧ ¬SameUnit f p
  | .covered n => 0 < a.openAmount ∧ Link v f p ∧ q = some true ∧
      BoundTo p f.book.second ∧ SameUnit f p ∧ Within p a n

theorem resolve_iff (v f p q a z) : resolve v f p q a = z ↔ Meaning v f p q a z := by
  by_cases empty : a.openAmount = 0
  · cases z <;> simp [resolve,Meaning,empty]
  have pos := Nat.pos_of_ne_zero empty
  cases l : linked v f p with
  | false => cases z <;> simp [Meaning,resolve,empty,pos,←link_iff,l]
  | true =>
    cases q with
    | none => cases z <;> simp [Meaning,resolve,empty,pos,←link_iff,l]
    | some x =>
      cases x with
      | false => cases z <;> simp [Meaning,resolve,empty,pos,←link_iff,l]
      | true =>
        cases b : signed p f.book.second <;> cases c : comparable f p <;> cases z <;>
          simp [Meaning,resolve,empty,pos,←link_iff,←signed_iff,←comparable_iff,b,c,l,←within_iff]

structure Result where
  duty : Bond
  account : Account
  agreement : Key
  pledge : Key
  asset : Object
  provider : Person
  finding : Finding
  deriving Repr, DecidableEq

def evaluate (v : Rule) (f : File) (p : Pledge) (q : Option Bool) : Option (List Result) :=
  (entries f).map fun xs => xs.map fun (b,a) =>
    ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,resolve v f p q a⟩

def Observed (v : Rule) (f : File) (p : Pledge) (q : Option Bool) (y : Result) :=
  ∃ xs, evaluate v f p q = some xs ∧ y ∈ xs


theorem result_iff (v f p q y) :
    Observed v f p q y ↔ Owed f y.duty y.account ∧
    y.agreement = f.book.first.source ∧ y.pledge = p.id ∧ y.asset = p.asset ∧ y.provider = p.provider ∧
    Meaning v f p q y.account y.finding := by
  rw [←owed_iff,←resolve_iff]
  constructor
  · rintro ⟨ys,h,m⟩
    obtain ⟨xs,g,rfl⟩ := Option.map_eq_some'.mp h
    obtain ⟨⟨b,a⟩,ma,rfl⟩ := List.mem_map.mp m
    exact ⟨⟨xs,g,ma⟩,rfl,rfl,rfl,rfl,rfl⟩
  · cases y with
    | mk b a doc id asset giver z =>
      simp only
      rintro ⟨⟨xs,h,m⟩,rfl,rfl,rfl,rfl,rfl⟩
      unfold Observed evaluate
      rw [h]
      exact ⟨_,rfl,List.mem_map.mpr ⟨(b,a),m,rfl⟩⟩

theorem covered_iff (v f p q b a n) :
    Observed v f p q ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,.covered n⟩ ↔
      Owed f b a ∧ Link v f p ∧ q = some true ∧ BoundTo p f.book.second ∧
      SameUnit f p ∧ 0 < n ∧ Within p a n := by
  simp only [result_iff,Meaning,true_and]
  constructor
  · rintro ⟨owed,pos,l,uq,bind,u,w⟩
    have cap : p.limit.cap ≠ some 0 := by
      obtain ⟨_,_,_,_,_,_,_,k⟩ := bind
      exact k
    refine ⟨owed,l,uq,bind,u,?_,w⟩
    rcases w.2.2 with eq|eq
    · omega
    · exact Nat.pos_of_ne_zero (fun k => cap (k ▸ eq))
  · rintro ⟨owed,l,uq,bind,u,pos,w⟩
    exact ⟨owed,Nat.lt_of_lt_of_le pos w.1,l,uq,bind,u,w⟩



theorem risk (v f p q b a n)
    (h : Observed v f p q ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,.covered n⟩) :
    Observed .lapse f p q ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,.unlinked⟩ ∧
    b.basis = .restitution ∧ b.object = .right f.right ∧ 0 < n ∧
    a.credited + n ≤ b.units ∧ (∀ c, p.limit.cap = some c → n ≤ c) := by
  obtain ⟨o,_,_,_,_,pos,w⟩ := (covered_iff ..).mp h
  obtain ⟨_,_,_,_,basis,_,_,obj,total,_⟩ := original _ _ _ ((owed_iff ..).mpr o)
  refine ⟨(result_iff ..).mpr ⟨o,rfl,rfl,rfl,rfl,Nat.lt_of_lt_of_le pos w.1,id⟩,
    basis,obj,pos,?_,w.2.1⟩
  exact Nat.le_trans (Nat.add_le_add_left w.1 _) (Nat.le_of_eq total)

theorem noConversion (v f p q y u m) (other : u ≠ .right f.right)
    (cap : p.limit = .upTo u m) (h : Observed v f p q y) :
    ∀ n, y.finding ≠ .covered n := by
  obtain ⟨_,_,_,_,_,w⟩ := (result_iff ..).mp h
  intro n eq
  rw [eq,Meaning] at w
  have k := w.2.2.2.2.1
  simp [SameUnit,cap,other] at k

open One.History One.History.ReturnLog

theorem ready_iff (v f p q) :
    (evaluate v f p q).isSome = true ↔ Exchange f ∧ Admissible (localBook f) := by
  rw [←check_iff,←safe_iff]
  cases e : check f <;> cases s : safe (localBook f) <;>
    simp [evaluate,entries,e,statement,s]

theorem empty_iff (v f p q) :
    evaluate v f p q = some [] ↔ Exchange f ∧ Admissible (localBook f) ∧
      ¬∃ b a, Owed f b a := by
  have existsRow : (∃ ys, evaluate v f p q = some ys ∧ ys ≠ []) ↔ ∃ b a, Owed f b a := by
    constructor
    · rintro ⟨ys,h,k⟩
      cases ys with
      | nil => contradiction
      | cons y ys =>
        exact ⟨_,_,((result_iff v f p q y).mp ⟨_,h,List.mem_cons_self ..⟩).1⟩
    · rintro ⟨b,a,o⟩
      have h : Observed v f p q
          ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,resolve v f p q a⟩ :=
        (result_iff ..).mpr ⟨o,rfl,rfl,rfl,rfl,(resolve_iff ..).mp rfl⟩
      obtain ⟨ys,k,m⟩ := h
      exact ⟨ys,k,by intro e; rw [e] at m; contradiction⟩
  rw [←existsRow,←and_assoc,←ready_iff]
  cases evaluate v f p q <;> simp



theorem title_iff (f p b a) :
    Observed .performance f p (some true)
      ⟨b,a,f.book.first.source,p.id,p.asset,p.provider,.needsTitle⟩ ↔
    Owed f b a ∧ 0 < a.openAmount ∧ BoundTo p f.book.first ∧ ¬BoundTo p f.book.second := by
  simp [result_iff,Meaning,Link]



def answer (v : Rule) (f : File) (p : Pledge) (q : Option Bool)
    (doc id : Key) (asset : Object) (d : Bond) :=
  (evaluate v f p q).map fun ys =>
    ys.filter fun y => y.agreement == doc && y.pledge == id && y.asset == asset && y.duty == d

theorem answer_iff (v f p q doc id asset d y) :
    (∃ ys, answer v f p q doc id asset d = some ys ∧ y ∈ ys) ↔
      Observed v f p q y ∧ doc = f.book.first.source ∧ id = p.id ∧
      asset = p.asset ∧ y.duty = d := by
  constructor
  · rintro ⟨ys,h,m⟩
    obtain ⟨xs,k,rfl⟩ := Option.map_eq_some'.mp h
    simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at m
    have obs : Observed v f p q y := ⟨xs,k,m.1⟩
    obtain ⟨_,a,b,c,_⟩ := (result_iff ..).mp obs
    exact ⟨obs,m.2.1.1.1.symm.trans a,m.2.1.1.2.symm.trans b,m.2.1.2.symm.trans c,m.2.2⟩
  · rintro ⟨obs,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,a,b,c,_⟩ := (result_iff ..).mp obs
    obtain ⟨xs,k,m⟩ := obs
    unfold answer
    rw [k]
    exact ⟨_,rfl,List.mem_filter.mpr ⟨m,by simp [a,b,c]⟩⟩

end Dogma.ReturnAnchor
