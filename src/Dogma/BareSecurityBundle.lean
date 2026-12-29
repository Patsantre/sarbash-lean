import Dogma.BareSecurity



set_option autoImplicit false
namespace Dogma.BareSecurity.Ordinary
open Cession.Bundle

structure Inventory where
  focus : Satellite
  other : List Satellite
  complete : Bool

  original : Bond
  provider : Person


  special : Evidence

def facility (i : Inventory) : Facility :=
  ⟨i.focus.term.key,i.provider,i.focus.holder,i.original⟩


def focus (i : Inventory) (named : Bool) :=
  {i.focus with term:={i.focus.term with named:=named}}

def stock (i : Inventory) (named : Bool) := focus i named :: i.other

def listed (f : File) (i : Inventory) (n : Bool) :=
  ready f && i.complete && i.original == f.book.secured.b &&
  f.primary.terms.security == some i.focus.term.key &&
  secures i.focus.kind && present f.route (focus i n) &&
  i.provider != f.route.old && i.provider != f.route.next &&
  (i.focus.kind != Link.guaranty || i.provider != f.route.debtor) &&
  Many.distinct (f.primary.b.key :: (stock i n).map (·.term.key)) &&
  linkedRight f.primary ((stock i n).filter (present f.route)) == f.primary

def Listed (f : File) (i : Inventory) (n : Bool) :=
  Live f ∧ i.complete = true ∧ i.original = f.book.secured.b ∧
  f.primary.terms.security = some i.focus.term.key ∧
  (i.focus.kind = .guaranty ∨ i.focus.kind = .collateral) ∧
  Attached f.route (focus i n) ∧
  i.provider ≠ f.route.old ∧ i.provider ≠ f.route.next ∧
  (i.focus.kind ≠ .guaranty ∨ i.provider ≠ f.route.debtor) ∧
  Many.Distinct (f.primary.b.key :: (stock i n).map (·.term.key)) ∧
  linkedRight f.primary ((stock i n).filter (present f.route)) = f.primary

theorem listed_iff (f i n) : listed f i n = true ↔ Listed f i n := by
  simp only [listed,Listed,Bool.and_eq_true,ready_iff,beq_iff_eq,secures,
    Bool.or_eq_true,present_iff,bne_iff_ne,Many.distinct_iff,and_assoc]

theorem binding (f i n) (h : Listed f i n) :
    Bound f (facility i) ∧ i.focus.primaryKey = f.primary.b.key ∧
    i.focus.deal = f.primary.b.deal ∧ i.focus.holder = f.primary.b.creditor := by
  obtain ⟨live,_,eq,_,_,a,o,x,_,d,_⟩ := h
  obtain ⟨deal,key,_,old,_⟩ := live.2.2.2.2.1
  have ne : (facility i).key ≠ f.primary.b.key := by
    cases d with
    | cons no _ =>
      intro bad
      exact no (List.mem_map.mpr ⟨focus i n,List.mem_cons_self ..,bad⟩)
  exact ⟨⟨eq,a.2.2.1,ne,o,x⟩,a.2.1.trans key.symm,a.1.trans deal.symm,
    a.2.2.1.trans old.symm⟩

def carry (f : File) (i : Inventory) (v : Reading) (s : Sale) (n : Bool) : Option Finding :=
  if listed f i n && sold f s then
    some (if take v (focus i n).term then .together else .excepted)
  else none

def assess (f : File) (i : Inventory) (v : Reading) : Request → Option Finding
  | .security keeps =>
    if listed f i true && keeps == Evidence.yes && i.special == Evidence.no
    then some .isolated else none
  | .main s => carry f i v s false
  | .both s => carry f i v s true

def Distribution (f : File) (i : Inventory) (v : Reading) (s : Sale) (n : Bool) (a : Finding) :=
  Listed f i n ∧ Sold f s ∧
  ((Default v (focus i n).term ∧ a = .together) ∨
   (¬ Default v (focus i n).term ∧ a = .excepted))

theorem carry_iff (f i v s n a) : carry f i v s n = some a ↔ Distribution f i v s n a := by
  simp only [carry,Distribution,Bool.and_eq_true,listed_iff,sold_iff,← take_iff]
  cases take v (focus i n).term <;> simp [listed_iff,sold_iff,and_assoc] <;>
    exact fun _ _ => eq_comm

theorem isolation_iff (f i v k) :
    assess f i v (.security k) = some .isolated ↔
    Listed f i true ∧ k = .yes ∧ i.special = .no := by
  simp [assess,listed_iff,and_assoc]

theorem assess_iff (f i v q a) : assess f i v q = some a ↔
    match q with
    | .security k => Listed f i true ∧ k = .yes ∧ i.special = .no ∧ a = .isolated
    | .main s => Distribution f i v s false a
    | .both s => Distribution f i v s true a := by
  cases q with
  | main s => exact carry_iff ..
  | both s => exact carry_iff ..
  | security k =>
    simp [assess,listed_iff,and_assoc]
    exact fun _ _ _ => eq_comm

theorem isolatedLoss (f i v k) (h : assess f i v (.security k) = some .isolated) :
    access f.primary.b (facility i) f.route.old = some (i.focus.term.key,i.provider) ∧
    (∀ p, access f.primary.b (moved f (facility i)) p = none) := by
  have a := ((isolation_iff ..).mp h).1
  have b := loss f (facility i) a.1 (binding f i true a).1
  exact ⟨b.1,b.2.1⟩


def bundle (f : File) (i : Inventory) (v : Reading) (s : Sale) (n : Bool) :=
  checked i.complete f.primary (event f s) f.route.date s.permitted v (stock i n)

def successor (f : File) (i : Inventory) (n : Bool) :=
  {focus i n with holder:=f.route.next}

theorem appears (f i v n) (h : Listed f i n) :
    successor f i n ∈ attached v f.route (stock i n) ↔ Default v (focus i n).term := by
  rw [follows]
  constructor
  · rintro ⟨a,_,_,d,e⟩
    have k := congrArg Satellite.term e
    change a.term = (focus i n).term at k
    rwa [←k]
  · intro d
    exact ⟨focus i n,List.mem_cons_self ..,h.2.2.2.2.2.1,d,rfl⟩




theorem bundle_iff (f i v s n a) :
    carry f i v s n = some a ↔
    Listed f i n ∧ s.pact.quantity = f.primary.b.units ∧
    ∃ b ys, bundle f i v s n = some (b,ys) ∧ b.b = acquired f ∧
      ((successor f i n ∈ ys ∧ a = .together) ∨
       (successor f i n ∉ ys ∧ a = .excepted)) := by
  rw [carry_iff]
  constructor
  · rintro ⟨l,⟨q,z,c,u,r⟩,k⟩
    have hl := l
    obtain ⟨_,complete,_,_,_,_,_,_,_,d,g⟩ := hl
    let ys := attached v f.route (stock i n)
    refine ⟨l,q,linkedRight z.acquired ys,ys,
      (checked_iff ..).mpr ⟨complete,g,(whole_iff ..).mpr ⟨z,c,u,d,rfl,rfl⟩⟩,r,?_⟩
    rwa [appears f i v n l]
  · rintro ⟨l,q,b,ys,e,_,k⟩
    obtain ⟨z,c,_,_,_,eq⟩ := (whole_iff ..).mp ((checked_iff ..).mp e).2.2
    change attached v f.route (stock i n) = ys at eq
    rw [←eq,appears f i v n l] at k
    exact ⟨l,⟨q,z,c,whole f s z q c⟩,k⟩



theorem defaultRule (f i s n) (l : Listed f i n) (ok : Sold f s)
    (law : i.focus.term.law = none) (pact : i.focus.term.contract = none) :
    carry f i .together s n = some .together ∧
    carry f i .enumerate s n = some (if n then .together else .excepted) := by
  simp [carry,(listed_iff ..).mpr l,(sold_iff ..).mpr ok,take,focus,law,pact]



theorem pointer_iff (f i v s n b ys) (l : Listed f i n)
    (ok : bundle f i v s n = some (b,ys)) :
    b.terms.security = some i.focus.term.key ↔ successor f i n ∈ ys := by
  have step := ((checked_iff ..).mp ok).2.2
  have r := (references _ _ _ _ _ _ b ys step i.focus.term.key).2.1
  obtain ⟨_,_,_,d,_,eq⟩ := (whole_iff ..).mp step
  have addr := l.2.2.2.1
  rw [r,and_iff_right addr]
  constructor
  · rintro ⟨a,m,k,_⟩
    rw [←eq] at m ⊢
    obtain ⟨o,u,_,_,rfl⟩ := (follows ..).mp m
    rcases List.mem_cons.mp u with h|h
    · subst o
      exact m
    · cases d with
      | cons _ tail =>
        cases tail with
        | cons unique _ =>
          exact False.elim (unique (List.mem_map.mpr ⟨o,h,k⟩))
  · intro m
    have g := l.2.2.2.2.1
    refine ⟨successor f i n,m,rfl,?_⟩
    simpa [secures,successor,focus] using g



def reserve (f : File) (i : Inventory) (cash : Nat) (separate : Bool) :=
  let a := if separate then moved f (facility i) else facility i
  i.focus.amount.map fun cap => potential f.primary.b a f.route.old cap cash

theorem reserveLoss (f i v k cash) (h : assess f i v (.security k) = some .isolated) :
    (∃ n, reserve f i cash false = some n ∧ 0 < n ∧
      reserve f i cash true = some 0) ↔
    (∃ cap, i.focus.amount = some cap ∧ 0 < cap) ∧ 0 < cash := by
  have l := ((isolation_iff ..).mp h).1
  cases e : i.focus.amount with
  | none => simp [reserve,e]
  | some cap =>
    obtain ⟨zero,strict,_⟩ := strictLoss f _ l.1 (binding f i true l).1 cap cash
    rw [zero] at strict
    simp [reserve,e,zero,strict]

end Dogma.BareSecurity.Ordinary
