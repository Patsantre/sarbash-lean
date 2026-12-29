import Dogma.Promise
set_option autoImplicit false
namespace Dogma.Personal.Promise



structure Cover where
  guaranty : Instrument
  words : Descriptor
  catalogue : List Bond
  agreements : List Deal
  signed : Moment
  spent : Nat
structure DebtBalance where
  file : File
  principal : Bond
  currency : Key
  due : Nat
  component : Obligations.Surety.Component



def Basis (x : DebtBalance) : Prop :=
  x.component=.principal → x.file.debt.conduct=.doAct ∧
    x.file.debt.object=.money x.currency ∧ x.due≤x.file.debt.units

instance (x : DebtBalance) : Decidable (Basis x) := by unfold Basis; infer_instance

def prepare (c : Cover) (x : DebtBalance) (t : Moment) : Frame :=
  ⟨c.guaranty,x.file.debt,
    now (included c.guaranty c.words c.catalogue c.agreements c.signed x.file) c.signed t x.file &&
    decide (c.guaranty.effectiveFrom ≤ t.day) && (x.principal == x.file.debt) &&
    c.guaranty.activeOn t.day && c.guaranty.covers x.component && decide (Basis x),
    some x.due,x.currency,c.spent⟩

def recover (c : Cover) (x : DebtBalance) (t : Moment) :=
  demand .ordinary (prepare c x t)

def Within (c : Cover) (x : DebtBalance) (t : Moment) :=
  Founded c.guaranty ∧
  included c.guaranty c.words c.catalogue c.agreements c.signed x.file=true ∧
  c.signed.through t=true ∧
  (∃ u, x.file.defaultAt=some u ∧ x.file.born.through u=true ∧ u.through t=true) ∧
  c.guaranty.effectiveFrom ≤ t.day ∧ x.principal=x.file.debt ∧
  c.guaranty.activeOn t.day=true ∧ c.guaranty.covers x.component=true ∧ Basis x ∧
  x.file.debt.debtor=c.guaranty.debtor ∧ x.file.debt.creditor=c.guaranty.creditor ∧
  (c.guaranty.scope=.specified x.file.debt.key ∨ c.guaranty.scope=.allExistingAndFuture)

theorem within_iff (c x t) : eligible (prepare c x t)=true ↔ Within c x t := by
  simp only [threshold,Within,prepare,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    available,and_assoc]

theorem recover_iff (c x t r) : recover c x t=some r ↔
    Within c x t ∧ 0<amount (prepare c x t) x.due ∧
    r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,x.file.debt.key,
      .money x.currency,amount (prepare c x t) x.due⟩ := by
  rw [recover,action,within_iff]
  simp [prepare,suit]

theorem onlyFuture (c x t r) (s : c.words=.series false true)
    (h : recover c x t=some r) : x.file.born.through c.signed=false := by
  have sel := ((recover_iff ..).mp h).1.2.1
  rw [s,portfolio] at sel
  exact sel.2.2.2.2.elim (fun v => by cases v.2) And.left

theorem twoDebts (c x y t u v lim)
    (cap : c.guaranty.totalPaymentLimit=some lim)
    (hx : recover c x t=some u) (hy : recover c y t=some v) (a b : Nat) :
    (a,b) ∈ plan (lim-c.spent) u.qty v.qty ↔
      a ≤ x.due ∧ b ≤ y.due ∧ a+b=min (lim-c.spent) (x.due+y.due) := by
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp hx
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp hy
  rw [plan_iff]
  simp [amount,prepare,cap]
  omega



def allocate (c : Cover) (x y : DebtBalance) (t : Moment) :=
  if x.principal.key=y.principal.key ∨ x.currency≠y.currency then []
  else match c.guaranty.totalPaymentLimit, recover c x t, recover c y t with
    | some n,some u,some v => plan (n-c.spent) u.qty v.qty
    | _,_,_ => []

theorem allocate_iff (c x y t a b) : (a,b) ∈ allocate c x y t ↔
    x.principal.key≠y.principal.key ∧ x.currency=y.currency ∧
    ∃ n u v, c.guaranty.totalPaymentLimit=some n ∧
      recover c x t=some u ∧ recover c y t=some v ∧
      a≤x.due ∧ b≤y.due ∧ a+b=min (n-c.spent) (x.due+y.due) := by
  unfold allocate
  split
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun e => h.elim e.1 (fun k => k e.2.1)
  · rename_i h
    simp [not_or] at h
    cases n : c.guaranty.totalPaymentLimit <;>
      cases u : recover c x t <;> cases v : recover c y t <;>
      simp [h.1,h.2,n,u,v]
    exact twoDebts _ _ _ _ _ _ _ n u v a b

theorem exchanged (c x y t a b) : (a,b) ∈ allocate c x y t ↔ (b,a) ∈ allocate c y x t := by
  simp only [allocate_iff]
  constructor
  · rintro ⟨i,j,n,u,v,k,p,q,s,d,e⟩
    exact ⟨Ne.symm i,j.symm,n,v,u,k,q,p,d,s,by rw [Nat.add_comm b, Nat.add_comm y.due,e]⟩
  · rintro ⟨i,j,n,v,u,k,q,p,d,s,e⟩
    exact ⟨Ne.symm i,j.symm,n,u,v,k,p,q,s,d,by rw [Nat.add_comm a, Nat.add_comm x.due,e]⟩

namespace Window
def both : Cover := ⟨bank,.series true true,[old.debt,fresh.debt],[11],a,0⟩
def future : Cover := {both with words:=.series false true}
def names : Cover := {both with words:=.document 11,guaranty:={bank with scope:=.specified 7}}
def owed (f : File) : DebtBalance := ⟨f,f.debt,1,f.debt.units,.principal⟩
def ask (c : Cover) (f : File) (t := Moment.mk 3 3) :=
  (recover c (owed f) t).map Suit.qty
theorem changes :
    ask future old=none ∧ ask future fresh=some 80 ∧ ask both old=some 70 ∧
    ask {future with spent:=70} fresh=some 30 ∧
    ask names fresh=none ∧ ask names old=some 70 ∧
    ask {names with agreements:=[]} old=none ∧
    ask future fresh ⟨3,2⟩=none ∧
    ask {future with guaranty:={bank with effectiveFrom:=4}} fresh=none ∧
    recover both {owed fresh with principal:=old.debt} ⟨3,3⟩=none ∧
    ask future {fresh with born:=a}=none ∧
    ask future {fresh with born:=⟨1,2⟩}=some 80 := by
  repeat' first | apply And.intro | rfl
def expires : Cover := {both with guaranty:={bank with activeOn:=fun d => decide (d<4)}}
def workFile : File := {old with debt:=work.b}
def loss : DebtBalance := ⟨workFile,work.b,1,40,.damages⟩
def lossCover : Cover := {both with guaranty:={work.i with covers:=fun x => x==.damages},words:=.document 11,catalogue:=[work.b]}
def assessLoss (c : Cover) := (recover c loss ⟨3,3⟩).map fun q => (q.asset,q.qty)

theorem coverage :
    ask expires old ⟨3,3⟩=some 70 ∧ ask expires old ⟨4,3⟩=none ∧
    ask expires fresh ⟨3,3⟩=some 80 ∧ ask expires fresh ⟨4,3⟩=none ∧
    ask {both with guaranty:={bank with activeOn:=fun _ => false}} old=none ∧
    ask {both with guaranty:={bank with covers:=fun _ => false}} old=none ∧
    ask both {old with debt:={old.debt with conduct:=.abstain}}=none ∧
    recover both {owed old with due:=71} ⟨3,3⟩=none ∧
    recover both {owed old with currency:=2} ⟨3,3⟩=none ∧
    ask both workFile=none ∧ assessLoss lossCover=some (.money 1,40) ∧
    assessLoss {lossCover with guaranty:={work.i with covers:=fun x => x==.principal}}=none ∧
    assessLoss {lossCover with guaranty:={work.i with activeOn:=fun _ => false}}=none ∧
    allocate both (owed old) (owed old) ⟨3,3⟩=[] ∧
    allocate both (owed fresh) {loss with currency:=2} ⟨3,3⟩=[] ∧
    (allocate both (owed old) (owed fresh) ⟨3,3⟩).length=51 := by
  repeat' first | apply And.intro | rfl

end Window
end Dogma.Personal.Promise
