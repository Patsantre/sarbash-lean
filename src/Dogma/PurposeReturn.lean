import Dogma.PurposeReturnFacts




set_option autoImplicit false
namespace Dogma.Sale.PurposeReturn

def sequence (f : File) (e : Stamp) : Bool :=
  wind (record f e) && e.uid != f.sale.terms.articleKey && e.uid != f.sale.terms.priceKey

def Chronology (f : File) (e : Stamp) : Prop :=
  let s := f.sale.terms
  let xs := (ledger f (some e)).events
  e.deal = s.deal ∧ e.time.through f.sale.atTime = true ∧ Trace.Admissible (backs f) ∧
  (∀ a ∈ xs, a.time.earlier e.time = true ∧ a.uid ≠ e.uid) ∧
  (∀ h ∈ backs f, e.time.earlier h.time = true ∧ h.uid ≠ e.uid ∧
    ∀ a ∈ xs, a.uid ≠ h.uid) ∧
  (∀ a ∈ xs, a.uid ≠ s.origin) ∧ (∀ a ∈ backs f, a.uid ≠ s.origin) ∧
  e.uid ≠ s.origin ∧ e.uid ≠ s.articleKey ∧ e.uid ≠ s.priceKey

theorem sequence_iff (f e) : sequence f e = true ↔ Chronology f e := by
  simp [sequence,wind,record,Chronology,ledger,Trace.ordered_iff,List.all_eq_true,and_assoc]

inductive Return where
  | noGround
  | outsideExample
  | owed (debt : Bond)
  | performed (debt : Bond) (act : Item ActionOnAsset)
  deriving DecidableEq, Repr



def settleBack (f : File) : Option Stamp → Option Return
  | none => if backs f == [] then some .noGround else none
  | some e =>
    if sequence f e then
      let b := obligation (record f e)
      match backs f with
      | [] => some (if transferred f (some e) then .owed b else .outsideExample)
      | [a] => if transferred f (some e) && givingBack f.sale.terms a
               then some (.performed b a) else none
      | _ => none
    else none



def Restores (f : File) (z : Option Stamp) : Return → Prop
  | .noGround => z = none ∧ backs f = []
  | .outsideExample => ∃ e, z = some e ∧ Chronology f e ∧ ¬ Acquired f z ∧ backs f = []
  | .owed b => ∃ e, z = some e ∧ Chronology f e ∧ Acquired f z ∧
      backs f = [] ∧ b = obligation (record f e)
  | .performed b h => ∃ e, z = some e ∧ Chronology f e ∧ Acquired f z ∧
      backs f = [h] ∧ Delivered f.sale.terms h ∧ b = obligation (record f e)

theorem settleBack_iff (f z k) : settleBack f z = some k ↔ Restores f z k := by
  cases z with
  | none => cases k <;> simp [settleBack,Restores]
  | some e =>
    cases t : sequence f e with
    | false => cases k <;> simp [settleBack,Restores,←sequence_iff,t]
    | true =>
      cases h : backs f with
      | nil =>
        cases g : transferred f (some e) <;> cases k <;>
          simp [settleBack,Restores,h,t,←sequence_iff,←transferred_iff,g,eq_comm (a:=obligation (record f e))]
      | cons a xs =>
        cases xs with
        | nil =>
          cases k <;> simp [settleBack,Restores,h,t,←sequence_iff,transferred_iff,back_iff]
          rename_i b y
          by_cases w : a = y
          · subst y; simp [eq_comm,and_assoc]
          · simp [w]
        | cons a' xs' => cases k <;> simp [settleBack,Restores,h,t,←sequence_iff]

structure View where
  goods : Account
  price : Account
  acquiredFrom : Option Bond
  endedBy : Option Stamp
  purpose : Option (Bond × Bond)
  forward : Option Bond
  owner : Person
  back : Return
  deriving DecidableEq, Repr



def describe (f : File) (z : Option Stamp) (r : Report) (k : Return) : View :=
  let s := f.sale.terms
  let acquired := transferred f z
  let ground := if z.isSome then none else some (transfer s,fee s)
  ⟨r.article,r.payment,if acquired then some (transfer s) else none,z,ground,
   if r.article.openAmount == 0 then none else ground.map Prod.fst,
   if acquired && backs f == [] then s.buyer else s.seller,k⟩

def evaluate (f : File) : Option View := do
  let z := closing f
  let r ← accounts f z
  let k ← settleBack f z
  return describe f z r k

def AsOf (f : File) : Option Stamp → Prop
  | none => ¬ ∃ e, Ends f e
  | some e => Ends f e

theorem asOf_iff (f z) : closing f = z ↔ AsOf f z := by
  cases z
  · exact continuing_iff f
  · exact closing_iff ..



def AtCut (f : File) (z : Option Stamp) (r : Report) (v : View) : Prop :=
  let s := f.sale.terms
  v.goods = r.article ∧ v.price = r.payment ∧
  (Acquired f z → v.acquiredFrom = some (transfer s)) ∧
  (¬ Acquired f z → v.acquiredFrom = none) ∧
  v.endedBy = z ∧
  (z = none → v.purpose = some (transfer s,fee s)) ∧
  (z ≠ none → v.purpose = none) ∧
  (z = none ∧ r.article.openAmount ≠ 0 → v.forward = some (transfer s)) ∧
  (z ≠ none ∨ r.article.openAmount = 0 → v.forward = none) ∧
  (Acquired f z ∧ backs f = [] → v.owner = s.buyer) ∧
  (¬ Acquired f z ∨ backs f ≠ [] → v.owner = s.seller)

theorem describe_iff (f z r k v) :
    describe f z r k = v ↔ AtCut f z r v ∧ v.back = k := by
  cases v
  rw [eq_comm]
  cases h : transferred f z <;> cases z <;> by_cases d : r.article.openAmount = 0 <;>
    simp [describe,AtCut,←transferred_iff,h,d,and_assoc]
  all_goals by_cases b : backs f = [] <;> simp [b]

def Reading (f : File) (v : View) : Prop :=
  ∃ z r, AsOf f z ∧ DealFacts f z r ∧ Restores f z v.back ∧ AtCut f z r v

theorem evaluate_iff (f v) : evaluate f = some v ↔ Reading f v := by
  simp only [Reading,←asOf_iff,←accounts_iff,←settleBack_iff,exists_eq_left]
  cases a : accounts f (closing f) with
  | none => simp [evaluate,a]
  | some r =>
    cases k : settleBack f (closing f) <;>
      simp [evaluate,a,k,describe_iff,and_comm,eq_comm (a:=v.back)]

end Dogma.Sale.PurposeReturn
