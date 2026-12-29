import Dogma.SaleNumbers




set_option autoImplicit false
namespace Dogma.Bilateral.Paper
open Sale

def parent (s : Sale.Terms) (x : Item Delivery) :=
  if x.what.forKey=s.articleKey then transfer s else fee s

def start (s : Sale.Terms) := max s.articleKey s.priceKey

def slip (s : Sale.Terms) (x : Item Delivery) : Link :=
  ⟨⟨start s + x.uid + 1,s.deal,x.uid,.statute,x.what.recipient,
      x.what.giver,.doAct,.information x.uid,1⟩,.supporting⟩

def present (d : DealFile) (x : Item Delivery) :=
  admitted d && d.events.any (fun y => y==x) && x.time.through d.atTime &&
    decide (volume (parent d.terms x) x.time d.events ≤ (parent d.terms x).units)

def record (d : DealFile) (x : Item Delivery) (asked : Bool) :=
  if present d x && (document (parent d.terms x) x asked).isSome
  then some (slip d.terms x) else none

def Accepted (d : DealFile) (x : Item Delivery) :=
  InScope d ∧ x ∈ d.events ∧ x.time.through d.atTime=true ∧
  (∃ n, Received (parent d.terms x) x.time d.events n ∧ n≤(parent d.terms x).units) ∧
  Qualifies (parent d.terms x) x

theorem record_iff (d x asked z) : record d x asked = some z ↔
    Accepted d x ∧ asked=true ∧ slip d.terms x=z := by
  simp [record,present,Accepted,admission,List.any_eq_true,receipt_iff,
    ← received_iff,and_assoc]

theorem apart (d x asked z) (h : record d x asked = some z) :
    d.terms.articleKey<z.duty.key ∧ d.terms.priceKey<z.duty.key ∧
    z.duty.source=x.uid ∧ z.duty.object=.information x.uid ∧
    z.duty.debtor=x.what.recipient ∧ z.duty.creditor=x.what.giver ∧ z.role=.supporting := by
  obtain ⟨_,_,rfl⟩ := (record_iff ..).mp h
  dsimp only [slip,start]
  exact ⟨Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _)),
    Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ _)),
    rfl,rfl,rfl,rfl,rfl⟩

theorem sameRecord (d x y a b z w) (h : record d x a = some z)
    (g : record d y b = some w) : z.duty.key=w.duty.key ↔ x=y := by
  obtain ⟨⟨scope,hx,_⟩,_,rfl⟩ := (record_iff ..).mp h
  obtain ⟨⟨_,hy,_⟩,_,rfl⟩ := (record_iff ..).mp g
  have ok := scope.2.2.2.2.2.2.1
  exact ⟨fun f => Trace.unique_id ok hx hy (Nat.add_left_cancel (Nat.succ.inj f)),
    fun e => by rw [e]⟩

def changed := {give with uid:=4}
def file := exampleFile [changed,pay]

theorem collision :
    ((document (transfer terms) changed true).map fun z => z.duty.key)=some 8 ∧
    (fee terms).key=8 ∧
    ((record file changed true).map fun z => z.duty.key)=some 13 ∧
    ((record file pay true).map fun z => z.duty.key)=some 12 ∧
    record file changed false=none ∧
    record file give true=none ∧ record file four true=none ∧
    record {file with atTime:=⟨2,1⟩} pay true=none ∧
    record {file with atTime:=⟨2,1⟩} changed true=some (slip terms changed) ∧
    record (exampleFile [changed,{pay with uid:=4}]) changed true=none ∧
    record (exampleFile [give,{changed with time:=⟨2,2⟩}]) {changed with time:=⟨2,2⟩} true=none := by
  decide
end Dogma.Bilateral.Paper
