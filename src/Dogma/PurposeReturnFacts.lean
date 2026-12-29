import Dogma.HandBack




set_option autoImplicit false
namespace Dogma.Sale.PurposeReturn
open Origin Signed

inductive Wording where
  | acknowledgePerformance
  | rescindSale
  deriving DecidableEq, Repr

structure Document where
  target : Draft
  text : Wording
  signatures : Assembly
  deriving DecidableEq, Repr



structure File where
  drafts : List Draft
  sale : DealFile
  paymentDeadline : Option Moment
  paper : Option (Item Document)
  acts : List (Item ActionOnAsset)
  deriving DecidableEq, Repr

abbrev Stamp := Item Unit

def stamp (p : Item Document) : Stamp := ⟨p.uid,p.deal,p.time,()⟩

def File.original (f : File) : Draft := ⟨f.sale.signatures.draft,f.sale.terms⟩



def effective (f : File) (p : Item Document) : Bool :=
  let m := p.what.signatures
  p.what.text == Wording.rescindSale && p.deal == f.sale.terms.deal &&
  p.what.target == f.original && m.draft == p.uid &&
  m.people == f.sale.signatures.people && concord m &&
  f.sale.terms.concluded.earlier p.time && p.time.through f.sale.atTime

def Agreement (f : File) (p : Item Document) : Prop :=
  p.what.text = .rescindSale ∧ p.deal = f.sale.terms.deal ∧
  p.what.target = ⟨f.sale.signatures.draft,f.sale.terms⟩ ∧
  p.what.signatures.draft = p.uid ∧
  p.what.signatures.people = f.sale.signatures.people ∧ Agreed p.what.signatures ∧
  f.sale.terms.concluded.earlier p.time = true ∧ p.time.through f.sale.atTime = true

theorem effective_iff (f p) : effective f p = true ↔ Agreement f p := by
  simp [effective,File.original,Agreement,concord_iff,and_assoc]

def closing (f : File) : Option Stamp := do
  let p ← f.paper
  if effective f p then some (stamp p) else none

def Ends (f : File) (e : Stamp) : Prop :=
  ∃ p, f.paper = some p ∧ Agreement f p ∧ e = stamp p

theorem closing_iff (f e) : closing f = some e ↔ Ends f e := by
  cases h : f.paper with
  | none => simp [closing,Ends,h]
  | some p =>
    cases k : effective f p <;>
      simp [closing,h,Ends,←effective_iff,k,eq_comm (a:=e)]

theorem continuing_iff (f) : closing f = none ↔ ¬ ∃ e, Ends f e := by
  simp only [← closing_iff]
  cases closing f <;> simp




def ledger (f : File) (z : Option Stamp) : DealFile :=
  ⟨f.sale.terms, f.sale.signatures, f.sale.events.filter (fun a => a.time.through f.sale.atTime),
    (z.map Item.time).getD f.sale.atTime⟩

def backs (f : File) := f.acts.filter fun a => a.time.through f.sale.atTime

def record (f : File) (e : Stamp) : EndFile :=
  ⟨ledger f (some e), e, f.sale.atTime, backs f⟩

theorem visible (f z a) :
    a ∈ (ledger f z).events ↔ a ∈ f.sale.events ∧ a.time.through f.sale.atTime = true := by
  simp [ledger,List.mem_filter]

theorem back_visible (f a) :
    a ∈ backs f ↔ a ∈ f.acts ∧ a.time.through f.sale.atTime = true := by
  simp [backs,List.mem_filter]


def Receipt (d : DealFile) : Prop :=
  Received (transfer d.terms) d.atTime d.events 1 ∧
  ∃ x, HandBack.items d = [x] ∧ Qualifies (transfer d.terms) x ∧ x.what.units = 1

theorem receipt_iff (d) : HandBack.single d = true ↔ Receipt d :=
  HandBack.single_iff d

def transferred (f : File) (z : Option Stamp) : Bool :=
  let d := ledger f z
  HandBack.single d && match f.paymentDeadline with
    | none => true
    | some t => decide (d.terms.price ≤ volume (fee d.terms) t d.events)



def Acquired (f : File) (z : Option Stamp) : Prop :=
  let d := ledger f z
  Receipt d ∧ ∀ t, f.paymentDeadline = some t →
    ∃ n, Received (fee d.terms) t d.events n ∧ d.terms.price ≤ n

theorem transferred_iff (f z) : transferred f z = true ↔ Acquired f z := by
  cases h : f.paymentDeadline <;>
    simp [transferred,Acquired,h,receipt_iff,←received_iff]



def coherent (d : DealFile) :=
  (d.events.all fun a => (transfer d.terms).direct a || (fee d.terms).direct a) &&
  (HandBack.items d == [] || HandBack.single d)

def DealFacts (f : File) (z : Option Stamp) (r : Report) : Prop :=
  let d := ledger f z
  selecting d.signatures f.drafts = [f.original] ∧ Result d r ∧
  (∀ a ∈ d.events, Qualifies (transfer d.terms) a ∨ Qualifies (fee d.terms) a) ∧
  (HandBack.items d = [] ∨ Receipt d)

def accounts (f : File) (z : Option Stamp) : Option Report :=
  let d := ledger f z
  if coherent d then Signed.read f.drafts d else none

theorem accounts_iff (f z r) : accounts f z = some r ↔ DealFacts f z r := by
  have h (d : DealFile) : coherent d = true ↔
      (∀ a ∈ d.events, Qualifies (transfer d.terms) a ∨ Qualifies (fee d.terms) a) ∧
      (HandBack.items d = [] ∨ Receipt d) := by
    simp [coherent,List.all_eq_true,direct_iff,receipt_iff]
  have eq : f.original = ⟨(ledger f z).signatures.draft,(ledger f z).terms⟩ := rfl
  simp only [accounts,DealFacts,eq,←h,←and_assoc,←read_iff]
  split <;> simp_all

theorem origin {f z r} (a : DealFacts f z r) :
    creates f.sale.signatures f.drafts f.sale.terms transfer ∧
    creates f.sale.signatures f.drafts f.sale.terms fee :=
  bothDebts (d:=ledger f z) ((read_iff f.drafts (ledger f z) r).mpr ⟨a.1,a.2.1⟩)



theorem source {f z r} (a : DealFacts f z r) (b : Acquired f z) :
    creates f.sale.signatures f.drafts f.sale.terms transfer ∧
    ∃ x ∈ f.sale.events, x.time.through f.sale.atTime = true ∧
      x.deal = f.sale.terms.deal ∧ x.what.forKey = f.sale.terms.articleKey ∧
      Owes (transfer f.sale.terms) x.what.giver x.what.recipient .doAct x.what.object 1 ∧
      x.what.units = 1 := by
  obtain ⟨x,h,q,u⟩ := b.1.2
  have m : x ∈ HandBack.items (ledger f z) := by rw [h]; simp
  obtain ⟨i,t⟩ := (visible ..).mp (List.mem_filter.mp m).1
  exact ⟨(origin a).1,x,i,t,q.1,q.2.1,q.2.2.1,u⟩

end Dogma.Sale.PurposeReturn
