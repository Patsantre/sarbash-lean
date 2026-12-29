import Dogma.PaymentRanksDecision






set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Series
open Refund (Case)

def interpret (v : Form) : Option Rule :=
  match v.change with
  | .common p => if v.limited && decide (p ∈ v.header.members) then some (.overlap p) else none
  | _ => read v

def Terms (v : Form) : Rule → Prop
  | .all => v.limited=false ∧ v.change=.silent
  | .each => v.limited=true ∧ v.change=.silent
  | .overlap p => v.limited=true ∧ v.change=.common p ∧ p ∈ v.header.members

theorem interpret_iff (v r) : interpret v=some r ↔ Terms v r := by
  rcases v with ⟨a,b,l,k⟩
  cases k <;> cases l <;> cases r <;>
    simp [interpret,Terms,read,eq_comm] <;> first | (split <;> simp_all [eq_comm]) | (constructor <;> rintro ⟨a,b⟩ <;> subst_vars <;> simp_all)

theorem extends_read {v r} (h : read v=some r) : Terms v r := by
  cases r with
  | all => exact (defaultFull _).mp h
  | each => exact (defaultParts _).mp h
  | overlap p =>
    obtain ⟨l,k,m,_⟩ := (Book.exception ..).mp h
    exact ⟨l,k,m⟩

def checkBook (x : File) (r : Rule) :=
  let c := x.c
  Edition.choice c.form c.signatures c.due x.force &&
    checks c.form c.signatures c.due c.cut r c.bank &&
    (events c).all (Allocation.valid c.form r x.sheet) &&
    c.form.parts.all (fun p => decide (Allocation.amount x.sheet c.bank c.cut p.who ≤ p.face))

def Books (x : File) (r : Rule) :=
  Terms x.c.form r ∧
  Allocation.Booked x.c.form x.c.signatures x.c.due x.c.cut r x.c.bank x.force x.sheet ∧
  ∀ p ∈ x.c.form.parts, Allocation.amount x.sheet x.c.bank x.c.cut p.who ≤ p.face

theorem books_iff (x r) :
    interpret x.c.form=some r ∧ checkBook x r=true ↔ Books x r := by
  simp only [interpret_iff,checkBook,Bool.and_eq_true,Edition.criterion,fair_iff,
    List.all_eq_true,Allocation.correct_iff,decide_eq_true_eq,Books,Allocation.Booked,
    events,and_assoc]

theorem ledger {x r} (rd : read x.c.form=some r) : Books x r ↔ Ledger x r := by
  constructor
  · exact fun h => ⟨⟨h.2.1.1.1,rd,by simp,by simp [debt],h.2.2⟩,h.2.1⟩
  · exact fun h => ⟨extends_read rd,h.2,h.1.2.2.2.2⟩




def series (c : Case) :=
  decide (c.payer ∈ c.form.header.members) && c.settled.through c.cut &&
  decide (0 < expense c) &&
  (events c).any (fun e => e.what.delivery.giver==c.payer && e.time==c.settled) &&
  (events c).all fun e =>
    (e.what.delivery.giver==c.payer && e.time.through c.settled) ||
    (e.what.delivery.giver==(debt c).debtor && (events c).all fun a =>
      a.what.delivery.giver != c.payer || e.time.earlier a.time)

def Stream (c : Case) :=
  c.payer ∈ c.form.header.members ∧ c.settled.through c.cut=true ∧
  0 < expense c ∧
  (∃ e ∈ events c, e.what.delivery.giver=c.payer ∧ e.time=c.settled) ∧
  ∀ e ∈ events c,
    (e.what.delivery.giver=c.payer ∧ e.time.through c.settled=true) ∨
    (e.what.delivery.giver=(debt c).debtor ∧
      ∀ a ∈ events c, a.what.delivery.giver=c.payer → e.time.earlier a.time=true)

theorem series_iff (c) : series c=true ↔ Stream c := by
  have imp (a b : Prop) [Decidable a] : (¬a ∨ b) ↔ (a → b) := by
    by_cases h : a <;> simp [h]
  simp [series,Stream,List.all_eq_true,List.any_eq_true,and_assoc,imp]

theorem parties {x r} (b : Books x r) :
    x.c.form.parts.map Part.who=x.c.form.header.members ∧
    EventKeys.Unique (x.c.form.parts.map Part.who) ∧
    (debt x.c).debtor ∉ x.c.form.header.members := by
  obtain ⟨eq,_,_,g,_⟩ := (united_iff ..).mp b.2.1.1.1
  rw [eq]
  have h := g.2.1
  cases h with
  | add fresh tail =>
    refine ⟨rfl,?_,fun z => fresh (List.mem_cons_of_mem _ z)⟩
    cases tail
    assumption

theorem single {x r} (b : Ledger x r) (s : Sequence x.c) : Stream x.c := by
  have ne := distinct b s
  have eptime (a) (k : a ∈ events x.c) (g : a.what.delivery.giver=x.c.payer) :
      a.time=x.c.settled := by
    rcases s.2.2.2 a k with d|p
    · exact (ne (d.1.symm.trans g)).elim
    · exact p.2
  refine ⟨s.1,s.2.1,s.2.2.1,?_,?_⟩
  · have hit (xs : List Line)
        (p : 0 < total (fun e => e.what.delivery.giver==x.c.payer) xs) :
        ∃ e ∈ xs, e.what.delivery.giver=x.c.payer := by
      induction xs with
      | nil => cases p
      | cons a xs ih =>
        by_cases h : a.what.delivery.giver=x.c.payer
        · exact ⟨a,by simp,h⟩
        · obtain ⟨e,m,w⟩ := ih (by simpa [total,h] using p)
          exact ⟨e,List.mem_cons_of_mem _ m,w⟩
    obtain ⟨e,k,g⟩ := hit (events x.c) s.2.2.1
    exact ⟨e,k,g,eptime e k g⟩
  · intro e k
    rcases s.2.2.2 e k with d|p
    · right
      exact ⟨d.1,fun a m g => by rw [eptime a m g];exact d.2⟩
    · exact .inl ⟨p.1,by simp [p.2,Moment.through]⟩

theorem flows {x r} (b : Books x r) (s : Stream x.c) :
    total (fun _ => true) (events x.c)=prior x.c+expense x.c := by
  have ne : (debt x.c).debtor ≠ x.c.payer :=
    fun h => (parties b).2.2 (h.symm ▸ s.1)
  exact (Pair.splitSum _ _ _ ne (fun e k =>
    ((s.2.2.2.2 e k).symm).imp And.left And.left)).symm

theorem full_balance {x r} (b : Books x r) (s : Stream x.c) {who}
    (fullCover : r=.all ∧ who≠[] ∨ (debt x.c).debtor ∈ who) :
    left x r who + prior x.c + expense x.c=(debt x.c).units := by
  have a := Allocation.receiptsEqual _ _ _ _ (parties b).2.1 b.2.1.2.2
  change sum (fun z => Allocation.amount x.sheet x.c.bank x.c.cut z.who) x.c.form.parts =
    total (fun _ => true) (events x.c) at a
  rw [Nat.add_assoc,←flows b s,←a,left,full _ _ _ _ _ fullCover,←distribute]
  have e := ((united_iff ..).mp b.2.1.1.1).2.2.1
  unfold debt
  rw [←e]
  have bound := b.2.2
  revert bound
  induction x.c.form.parts with
  | nil => intro; rfl
  | cons z zs ih =>
    intro h
    simp only [List.forall_mem_cons] at h
    rw [sum,sum,ih h.2,Nat.sub_add_cancel h.1]

def Ready (x : File) (r : Rule) :=
  Books x r ∧ Stream x.c ∧ expense x.c + left x r [x.c.payer] = opening x r

theorem solid_ready {x} (b : Books x .all) (s : Stream x.c) : Ready x .all := by
  have h := full_balance b s (who:=[x.c.payer]) (.inl ⟨rfl,by simp⟩)
  exact ⟨b,s,by simp only [opening];omega⟩



def assess (x : File) : Option (Rule × Promise.Result) :=
  (interpret x.c.form).bind fun r =>
    let p := left x r [x.c.payer]
    if checkBook x r && series x.c && (expense x.c + p == opening x r) then
      some (r,⟨left x r [(debt x.c).debtor],expense x.c,p⟩)
    else none

def Accounted (x : File) (r : Rule) (z : Promise.Result) :=
  Ready x r ∧ z.creditor + prior x.c + z.successor = (debt x.c).units ∧
  z.successor=expense x.c ∧ z.freeLimit + z.successor = opening x r

theorem assess_iff (x r z) : assess x=some (r,z) ↔ Accounted x r z := by
  simp only [assess,Option.bind_eq_some]
  constructor
  · rintro ⟨q,u,g⟩
    split at g
    · rename_i h
      simp only [Bool.and_eq_true,series_iff,beq_iff_eq] at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g)
      have b := (books_iff ..).mp ⟨u,h.1.1⟩
      exact ⟨⟨b,h.1.2,h.2⟩,full_balance b h.1.2 (.inr (List.mem_cons_self ..)),
        rfl,(Nat.add_comm ..).trans h.2⟩
    · cases g
  · rcases z with ⟨n,p,f⟩
    rintro ⟨⟨b,s,cap⟩,bal,eq,lim⟩
    change p=expense x.c at eq
    change n+prior x.c+p=(debt x.c).units at bal
    change f+p=opening x r at lim
    have m := full_balance b s (who:=[(debt x.c).debtor]) (.inr (List.mem_cons_self ..))
    have hn : left x r [(debt x.c).debtor]=n := by omega
    have hf : left x r [x.c.payer]=f := by omega
    obtain ⟨rd,ch⟩ := (books_iff ..).mpr b
    exact ⟨r,rd,by simp [ch,(series_iff _).mpr s,(show expense x.c+f=opening x r by omega),hn,eq,hf]⟩

theorem legacy_iff (x r z) :
    external x=some (r,z) ↔
    assess x=some (r,z) ∧ read x.c.form=some r ∧ Sequence x.c := by
  rw [external_iff,assess_iff]
  constructor
  · rintro ⟨⟨b,s,a⟩,h,g,k⟩
    have rd := b.1.2.1
    exact ⟨⟨⟨(ledger rd).mpr b,single b s,a⟩,h,g,by rw [k,g,Nat.add_comm,a]⟩,rd,s⟩
  · rintro ⟨⟨⟨b,_,a⟩,h,g,k⟩,rd,s⟩
    exact ⟨⟨(ledger rd).mp b,s,a⟩,h,g,by omega⟩

theorem posted {x r z} (h : assess x=some (r,z)) :
    Promise.post ((debt x.c).units-prior x.c) (opening x r) (expense x.c)=some z ∧
    left x r [(debt x.c).debtor]=z.creditor ∧ left x r [x.c.payer]=z.freeLimit := by
  obtain ⟨⟨b,s,a⟩,bal,g,k⟩ := (assess_iff ..).mp h
  have m := full_balance b s (who:=[(debt x.c).debtor]) (.inr (List.mem_cons_self ..))
  rw [Promise.post_iff]
  exact ⟨⟨by omega,g,by omega⟩,by omega,by omega⟩



theorem common_limit {x p z} (h : assess x=some (.overlap p,z))
    (who : List Person) (nonempty : who≠[]) (members : ∀ i ∈ who, i ∈ x.c.form.header.members) :
    left x (.overlap p) who=z.freeLimit ∧
    z.freeLimit + expense x.c =
      min ((debt x.c).units-prior x.c) (Allocation.towards p x.c.form.parts) ∧
    (z.creditor=0 ↔ z.freeLimit=0 ∧
      (debt x.c).units ≤ prior x.c + Allocation.towards p x.c.form.parts) := by
  obtain ⟨g,bal,amount,cap⟩ := (assess_iff ..).mp h
  rw [amount] at bal cap
  simp only [opening] at cap
  refine ⟨?_,cap,by omega⟩
  have onlySlot (ls : List Person) (ne : ls≠[]) (m : ∀ i ∈ ls, i ∈ x.c.form.header.members)
      (a : Part) : access (.overlap p) (debt x.c).debtor ls a = (p==a.who) := by
    apply Bool.eq_iff_iff.mpr
    rw [access_iff,beq_iff_eq]
    constructor
    · rintro ⟨i,t,d|f|⟨f,_⟩|f⟩
      · exact ((parties g.1).2.2 (d ▸ m i t)).elim
      · cases f
      · cases f
      · exact Rule.overlap.inj f
    · intro eq
      cases ls with
      | nil => contradiction
      | cons i is => exact ⟨i,List.mem_cons_self ..,.inr (.inr (.inr (congrArg Rule.overlap eq)))⟩
  rw [←(posted h).2.2]
  simp only [left,capacity,onlySlot who nonempty members,
    onlySlot [x.c.payer] (by simp) (by simp [g.2.1.1])]

end Dogma.Personal.Team.Book.Account.PaymentRanks.Series
