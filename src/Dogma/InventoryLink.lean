import Dogma.BareSecurityGuarantee




set_option autoImplicit false
namespace Dogma.BareSecurity.Ordinary.InventoryLink
open Cession.Bundle

inductive Source where
  | inventory
  | written (key : Key)
  deriving Repr, DecidableEq

def freeOfOthers (f : File) (i : Inventory) :=
  i.other.all (fun x => !(present f.route x && secures x.kind))

def located (f : File) (i : Inventory) (r : Source) :=
  let k := i.focus.term.key
  match r with
  | .inventory =>
    match f.primary.terms.security with
    | some u => u==k
    | none => freeOfOthers f i
  | .written w => w==k && (f.primary.terms.security.isNone || f.primary.terms.security==some k)

def Unique (f : File) (i : Inventory) :=
  ∀ x ∈ i.other, Attached f.route x → x.kind ≠ .guaranty ∧ x.kind ≠ .collateral

def Identified (f : File) (i : Inventory) (r : Source) :=
  let k := i.focus.term.key
  match r with
  | .inventory => f.primary.terms.security=some k ∨ (f.primary.terms.security=none ∧ Unique f i)
  | .written w => w=k ∧ (f.primary.terms.security=none ∨ f.primary.terms.security=some k)

theorem unique_iff (f i) : freeOfOthers f i=true ↔ Unique f i := by
  simp only [freeOfOthers,Unique,List.all_eq_true,← present_iff]
  constructor
  · intro w x e u
    simpa [u,secures] using w x e
  intro w x e
  cases q : present f.route x with
  | false => rfl
  | true => simp [secures,(w x e q).1,(w x e q).2]

theorem located_iff (f i r) : located f i r=true ↔ Identified f i r := by
  cases r <;> cases e : f.primary.terms.security <;>
    simp [located,Identified,unique_iff,e]

def valid (f : File) (i : Inventory) (r : Source) (n : Bool) :=
  ready f && i.complete && i.original==f.book.secured.b && located f i r &&
  secures i.focus.kind && present f.route (focus i n) &&
  i.provider != f.route.old && i.provider != f.route.next &&
  (i.focus.kind != Link.guaranty || i.provider != f.route.debtor) &&
  Many.distinct (f.primary.b.key :: (stock i n).map (·.term.key)) &&
  linkedRight f.primary ((stock i n).filter (present f.route)) == f.primary

def AttachedTo (f : File) (i : Inventory) (r : Source) (n : Bool) :=
  Live f ∧ i.complete=true ∧ i.original=f.book.secured.b ∧ Identified f i r ∧
  (i.focus.kind=.guaranty ∨ i.focus.kind=.collateral) ∧ Attached f.route (focus i n) ∧
  i.provider ≠ f.route.old ∧ i.provider ≠ f.route.next ∧
  (i.focus.kind ≠ .guaranty ∨ i.provider ≠ f.route.debtor) ∧
  Many.Distinct (f.primary.b.key :: (stock i n).map (·.term.key)) ∧
  linkedRight f.primary ((stock i n).filter (present f.route))=f.primary

theorem valid_iff (f i r n) : valid f i r n=true ↔ AttachedTo f i r n := by
  simp only [valid,AttachedTo,Bool.and_eq_true,ready_iff,beq_iff_eq,located_iff,secures,
    Bool.or_eq_true,present_iff,bne_iff_ne,Many.distinct_iff,and_assoc]

theorem presentKey (f i n k) (p : f.primary.terms.security=some k) :
    valid f i .inventory n=listed f i n := by
  apply Bool.eq_iff_iff.mpr
  simp [valid_iff,listed_iff,AttachedTo,Listed,Identified,p]

theorem binding (f i r n) (h : AttachedTo f i r n) :
    Bound f (facility i) ∧ i.focus.primaryKey=f.primary.b.key ∧
    i.focus.deal=f.primary.b.deal ∧ i.focus.holder=f.primary.b.creditor := by
  obtain ⟨live,_,eq,_,_,a,o,x,_,d,_⟩ := h
  obtain ⟨deal,key,_,old,_⟩ := live.2.2.2.2.1
  have ne : (facility i).key ≠ f.primary.b.key := by
    cases d with
    | cons no _ =>
      intro bad
      exact no (List.mem_map.mpr ⟨focus i n,List.mem_cons_self ..,bad⟩)
  exact ⟨⟨eq,a.2.2.1,ne,o,x⟩,a.2.1.trans key.symm,a.1.trans deal.symm,
    a.2.2.1.trans old.symm⟩

def follow (f : File) (i : Inventory) (r : Source) (v : Reading) (s : Sale) (n : Bool) :=
  if valid f i r n && sold f s then
    some (if take v (focus i n).term then Finding.together else .excepted)
  else none

def applyTo (f : File) (i : Inventory) (r : Source) (v : Reading) : Request → Option Finding
  | .security k =>
    if valid f i r true && k==Evidence.yes && i.special==Evidence.no
    then some .isolated else none
  | .main s => follow f i r v s false
  | .both s => follow f i r v s true

theorem old (f i v x k) (p : f.primary.terms.security=some k) :
    applyTo f i .inventory v x=assess f i v x := by
  cases x <;> simp only [applyTo,assess,follow,carry,presentKey f i _ k p]

theorem isolated_iff (f i r v k) :
    applyTo f i r v (.security k)=some .isolated ↔
      AttachedTo f i r true ∧ k=.yes ∧ i.special=.no := by
  simp [applyTo,valid_iff,and_assoc]

theorem losing (f i r v k) (h : applyTo f i r v (.security k)=some .isolated) :
    access f.primary.b (facility i) f.route.old=some (i.focus.term.key,i.provider) ∧
    (∀ p, access f.primary.b (moved f (facility i)) p=none) := by
  have q := ((isolated_iff ..).mp h).1
  have l := loss f (facility i) q.1 (binding f i r true q).1
  exact ⟨l.1,l.2.1⟩
end Dogma.BareSecurity.Ordinary.InventoryLink
