import Dogma.SalePartsView



set_option autoImplicit false
namespace Dogma.Sale.Parts
open Signed Titles

def single (f : File) : Stock := ⟨f.s.price,[]⟩

theorem single_iff (f x) : Proper f (single f) x ↔ Marked f x := by
  cases e : x.package <;> simp [e,Proper,single,lots,Marked,and_left_comm]

variable {f : File} {s : Stock} {r : Report}

theorem atMostOne (h : Titles.History f r) :
    paid (seen f) = [] ∨ paid (seen f) = [(f.bag,f.s.price)] := by
  obtain ⟨_,_,ok,_,ex⟩ := h.2.2
  obtain ⟨scope,_,n,_,g,_,cost,_⟩ := h.2.1
  have pos : 0 < f.s.price := scope.2.2.2.2.1
  have v : n = total (paid (seen f)) := ((received_iff ..).mpr g).symm.trans
    (volume_eq f (single f) (seen f) (fun _ m => (List.mem_filter.mp m).2)
      (fun x m => (single_iff ..).mpr (ok x m)))
  have le : total (paid (seen f)) ≤ f.s.price := by
    have a : r.payment.credited + r.payment.openAmount = f.s.price := cost.1
    have b := cost.2.1
    omega
  have one : ∀ x ∈ paid (seen f), x = (f.bag,f.s.price) := by
    rintro ⟨k,u⟩ m
    obtain ⟨x,i,p,w⟩ := (inPaid ..).mp m
    rcases ok x i with ⟨a,_⟩ | ⟨a,_,b⟩
    · simp [p] at a
    exact Prod.ext (Option.some.inj (p.symm.trans a)) (w.symm.trans b)
  cases a : paid (seen f) with
  | nil => exact .inl rfl
  | cons x xs =>
    rw [a] at one le
    have hx := one x (.head _)
    cases xs with
    | nil => exact .inr (by rw [hx])
    | cons y ys =>
      have hy := one y (.tail _ (.head _))
      simp only [total,hx,hy] at le
      omega

theorem oldDomain (f r) : History f (single f) r ↔ Titles.History f r := by
  constructor
  · rintro ⟨pick,d,o,m,_,_,ok,g,p,_⟩
    exact ⟨pick,d,o,m,fun x i => (single_iff ..).mp (ok x i),g,p⟩
  intro h
  obtain ⟨o,m,ok,g,p⟩ := h.2.2
  refine ⟨h.1,h.2.1,o,m,.add (by simp [single]) .nil,?_,fun x i =>
    (single_iff ..).mpr (ok x i),g,p,?_⟩
  · intro l mem
    have a : l = (f.bag,f.s.price) := by simpa [lots,single] using mem
    rw [a]
    exact h.2.1.1.2.2.2.2.1
  · rcases atMostOne h with v | v <;> rw [v]
    · exact .nil
    · exact .add (by simp) .nil

theorem oldInspect (f) : Parts.inspect f (single f) = Titles.inspect f := by
  apply option_ext
  intro r
  rw [Parts.inspect_iff,Titles.inspect_iff,oldDomain]

theorem oldMoney (h : Titles.History f r) :
    PaidLot f f.bag ↔ r.payment.openAmount = 0 := by
  have eq : PaidLot f f.bag ↔ ∃ n, (f.bag,n) ∈ paid (seen f) := by
    constructor
    · rintro ⟨x,m,p⟩
      exact ⟨_,(inPaid ..).mpr ⟨x,m,p,rfl⟩⟩
    rintro ⟨n,m⟩
    obtain ⟨x,i,p,_⟩ := (inPaid ..).mp m
    exact ⟨x,i,p⟩
  rw [eq,(accounting ((oldDomain ..).mpr h)).2.2.2.2.1]
  have pos : 0 < f.s.price := h.2.1.1.2.2.2.2.1
  rcases atMostOne h with e | e <;> simp [e,total,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]

theorem oldStart (h : Titles.History f r) :
    seen f = [] ↔ r.article.openAmount ≠ 0 ∧ r.payment.openAmount ≠ 0 := by
  rw [Ne,Ne,handed_iff ((oldDomain ..).mpr h),←oldMoney h]
  constructor
  · intro e
    simp [Handed,PaidLot,e]
  rintro ⟨a,b⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x m
  rcases h.2.2.2.2.1 x m with ⟨e,_⟩ | ⟨e,_⟩
  · exact a ⟨x,m,e⟩
  · exact b ⟨x,m,e⟩

theorem oldOwners (h : Titles.History f r) (w) :
    owners f r .delivery w f.bag = titles f r w := by
  obtain ⟨_,_,_,_,_,_,_,yes,no,_⟩ := h.2.1
  have m := (money_iff f f.bag).trans (oldMoney h)
  have cash := h.2.2.2.1
  by_cases g : r.article.openAmount = 0
  · have e : r.owner = f.s.buyer := yes g
    cases w <;> by_cases p : r.payment.openAmount = 0 <;>
      simp [owners,titles,known,passes,oldStart h,cash,e,m,g,p]
  · have e : r.owner = f.s.seller := no g
    cases w <;> by_cases p : r.payment.openAmount = 0 <;>
      simp [owners,titles,known,passes,oldStart h,cash,e,m,g,p]

    have ng : (r.article.openAmount == 0) = false := Bool.eq_false_iff.mpr (by simpa)
    have np : (r.payment.openAmount == 0) = false := Bool.eq_false_iff.mpr (by simpa)
    simp [ng,np]

theorem chosenRow (f c) : choose f [row f c] = some c := by
  apply (choose_iff ..).mpr
  simp [rows,row]



theorem oldAnswer (f w) :
    Parts.answer f (single f) [row f .delivery] w f.bag = Titles.answer f w := by
  have reg : f.bag ∈ (lots f (single f)).map Prod.fst := .head _
  rw [Parts.answer,if_pos reg,oldInspect,Titles.answer]
  cases e : Titles.inspect f with
  | none => rfl
  | some r =>
    have h := (Titles.inspect_iff ..).mp e
    simp [bind,Option.bind,pure,chosenRow,render,oldOwners h]




theorem overlap (h : History f s r) (w : Reading) :
    Parts.answer f s [row f .delivery] w f.bag = Titles.answer f w ↔
      paid (seen f) = [] ∨ paid (seen f) = [(f.bag,f.s.price)] := by
  have reg : f.bag ∈ (lots f s).map Prod.fst := .head _
  rw [Parts.answer,if_pos reg,(Parts.inspect_iff ..).mpr h,Titles.answer]
  constructor
  · intro e
    cases old : Titles.inspect f with
    | none => simp [old,chosenRow,bind,Option.bind,pure] at e
    | some z => exact atMostOne ((Titles.inspect_iff ..).mp old)
  intro shape
  obtain ⟨o,m,_,_,p,g,b,_⟩ := h.2.2
  have old : Titles.History f r := by
    refine ⟨h.1,h.2.1,o,m,?_,g,b⟩
    intro x i
    rcases p x i with a | ⟨k,e,q,_⟩
    · exact .inl a
    have u := (inPaid (seen f) k x.act.what.units).mpr ⟨x,i,e,rfl⟩
    rcases shape with zero | full
    · simp [zero] at u
    simp [full] at u
    exact Or.inr ⟨e.trans (congrArg some u.1),q,u.2⟩
  simp [bind,Option.bind,pure,chosenRow,render,oldOwners old,(Titles.inspect_iff ..).mpr old]


theorem emptyAtSigning (h : History f s r) : seen (asOf f f.s.concluded) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x i
  have endAt : f.s.concluded.through f.cut = true := h.2.1.1.2.2.2.2.2.1
  have t : x.act.time.through f.s.concluded = true := (List.mem_filter.mp i).2
  rw [earlierSeen f _ endAt] at i
  have m := (List.mem_filter.mp i).1
  have d : x.act.deal = f.s.deal := by
    rcases h.2.2.2.2.2.2.1 x m with ⟨_,a,_⟩ | ⟨_,_,a,_⟩ <;> exact a.1
  have earlier : f.s.concluded.earlier x.act.time = true :=
    (h.2.1.1.2.2.2.2.2.2.2 _ (List.mem_map.mpr ⟨x,m,rfl⟩) d).1
  simp only [Moment.through_iff,Moment.before_iff] at t earlier
  omega

def initial (b : Bond) := Outstanding.Request.mk b.deal b.key b.answer

theorem atSigning (h : History f s r) {ds c} (doc : choose f ds = some c)
    (w : Reading) {k} (reg : k ∈ (lots f s).map Prod.fst) :
    Parts.answer (asOf f f.s.concluded) s ds w k =
      some ⟨some ⟨f.s.thing,if c = .conclusion then f.s.buyer else f.s.seller,k,f.s.buyer⟩,
        some (initial (transfer f.s)),some (initial (fee f.s)),[]⟩ := by
  let t := f.s.concluded
  have refl : t.through t = true := by simp [Moment.through]
  obtain ⟨z,a,_⟩ := earlierHistory h t refl h.2.1.1.2.2.2.2.2.1
  have nil : seen (asOf f t) = [] := emptyAtSigning h
  have price : 0 < f.s.price := (obligations h).2.2.2.2
  have g : z.article = ⟨0,1,0⟩ := by
    rw [←(balances a).1]
    simp [balance,deal,nil,settle,volume,transfer]
  have p : z.payment = ⟨0,f.s.price,0⟩ := by
    rw [←(balances a).2]
    simp [balance,deal,nil,settle,volume,fee]
    rfl
  have sel : choose (asOf f t) ds = some c := doc
  have inside : k ∈ (lots (asOf f t) s).map Prod.fst := reg
  change Parts.answer (asOf f t) s ds w k = _
  rw [Parts.answer,if_pos inside,(Parts.inspect_iff ..).mpr a]
  have termsEq : (asOf f t).s = f.s := rfl
  cases c <;> simp [bind,Option.bind,pure,sel,render,owners,known,nil,passes,g,p,
    claim,initial,transfer,fee,Bond.answer,Nat.ne_of_gt price,termsEq]

theorem sameLot {ls : List Lot} {k n m} (u : EventKeys.Unique (ls.map Prod.fst))
    (i : (k,n) ∈ ls) (j : (k,m) ∈ ls) : n = m := by
  induction ls with
  | nil => cases i
  | cons l ls ih =>
    cases u with
    | add fresh rest =>
      rcases List.mem_cons.mp i with rfl | a
      · rcases List.mem_cons.mp j with b | b
        · exact (congrArg Prod.snd b).symm
        · exact False.elim (fresh (List.mem_map.mpr ⟨_,b,rfl⟩))
      · rcases List.mem_cons.mp j with rfl | b
        · exact False.elim (fresh (List.mem_map.mpr ⟨_,a,rfl⟩))
        exact ih rest a b

theorem lot_iff (h : History f s r) {k n} (reg : (k,n) ∈ lots f s) :
    PaidLot f k ↔ (k,n) ∈ paid (seen f) := by
  constructor
  · rintro ⟨x,i,p⟩
    have a := (inPaid (seen f) k x.act.what.units).mpr ⟨x,i,p,rfl⟩
    rwa [sameLot h.2.2.2.2.1 (registered h _ _ a) reg] at a
  intro m
  obtain ⟨x,i,p,_⟩ := (inPaid ..).mp m
  exact ⟨x,i,p⟩

theorem part_le {ls : List Lot} {k n} (i : (k,n) ∈ ls) : n ≤ total ls := by
  induction ls with
  | nil => cases i
  | cons l ls ih =>
    rcases List.mem_cons.mp i with rfl | a
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih a) (Nat.le_add_left _ _)



theorem smaller (h : History f s r) {k n} (reg : (k,n) ∈ lots f s)
    (lt : r.payment.credited < n) (partialPrice : r.payment.credited < f.s.price)
    (c : Clause) :
    (owners f r c .successive k).map Owners.payee = some f.s.buyer ∧
    claim (fee f.s) r.payment = some ⟨f.s.deal,f.s.priceKey,
      ⟨f.s.seller,f.s.buyer,.doAct,.money f.s.currency,f.s.price - r.payment.credited⟩⟩ := by
  obtain ⟨a,_,b,_⟩ := accounting h
  have no : ¬PaidLot f k := fun p => Nat.not_le.mpr lt
    (by rw [a]; exact part_le ((lot_iff h reg).mp p))
  have z : r.payment.openAmount ≠ 0 := by omega
  have eq : f.s.price - r.payment.credited = r.payment.openAmount := by omega
  simp only [owners,money_iff,no,if_false]
  simp [known,claim,z,eq,fee,Bond.answer]



theorem justOne (h : History f s r) (one : r.payment.credited = 1) :
    ∃ k, (k,1) ∈ lots f s ∧ r.payment.openAmount + 1 = f.s.price ∧
      ∀ j ∈ (lots f s).map Prod.fst, ∀ c, (owners f r c .successive j).map Owners.payee =
        some (if j = k then f.s.seller else f.s.buyer) := by
  obtain ⟨a,_,b,_⟩ := accounting h
  have sum : total (paid (seen f)) = 1 := a.symm.trans one
  have pos (l : Lot) (i : l ∈ paid (seen f)) : 0 < l.2 :=
    h.2.2.2.2.2.1 l (registered h _ _ i)
  have singlePaid : ∃ k, paid (seen f) = [(k,1)] := by
    cases e : paid (seen f) with
    | nil => simp [e,total] at sum
    | cons l ls =>
      rw [e] at sum pos
      have x := pos l (.head _)
      cases ls with
      | nil =>
        simp [total] at sum
        exact ⟨l.1,by rw [←sum]⟩
      | cons u us =>
        have y := pos u (.tail _ (.head _))
        simp only [total] at sum
        omega
  obtain ⟨k,e⟩ := singlePaid
  refine ⟨k,registered h k 1 (by simp [e]),by omega,?_⟩
  intro j _ c
  have lot : PaidLot f j ↔ j = k := by
    constructor
    · rintro ⟨x,m,p⟩
      have q := (inPaid (seen f) j _).mpr ⟨x,m,p,rfl⟩
      simp [e] at q
      exact q.1
    · rintro rfl
      obtain ⟨x,i,p,_⟩ := (inPaid (seen f) j 1).mp (by simp [e])
      exact ⟨x,i,p⟩
  simp only [owners,money_iff,lot]
  simp [known]

namespace Service
open Origin Specific



structure File where
  signs : Assembly
  texts : List Proposal
  task : Bond
  start : Moment
  acts : List (Item Delivery)
  cut : Moment
  deriving Repr, DecidableEq

def log (f : File) := f.acts.filter fun a => a.time.through f.cut

def material (x : Item Delivery) :=
  match x.what.object with
  | .thing _ | .money _ => true
  | _ => false

def termsOK (f : File) (k : Nat) :=
  meeting f.signs f.texts none (.create f.task) == some (.established f.task) &&
  f.task.conduct == Mode.doAct && f.task.object == Object.service k &&
  f.start.through f.cut && Trace.ordered (log f) &&
  (log f).all fun a => f.start.earlier a.time && a.uid != f.task.source && f.task.direct a

def Applies (f : File) (k : Nat) :=
  f.texts.filter (fun a => a.version == f.signs.draft) =
    [⟨f.signs.draft,none,.create f.task⟩] ∧
  CanChange ⟨.bilateral f.signs,false,false,0⟩ f.task ∧ f.task.basis = .agreement ∧
  0 < f.task.units ∧ f.task.conduct = .doAct ∧ f.task.object = .service k ∧
  f.start.through f.cut = true ∧ Trace.Admissible (log f) ∧
  ∀ a ∈ log f, f.start.earlier a.time = true ∧ a.uid ≠ f.task.source ∧ Qualifies f.task a

theorem terms_iff (f k) : termsOK f k = true ↔ Applies f k := by
  simp [termsOK,Applies,meeting_iff,Permitted,Formation,Trace.ordered_iff,
    List.all_eq_true,direct_iff,and_assoc]

def review (f : File) (k : Nat) : Option (Account × List (Item Delivery)) :=
  let a := balance f.task f.cut (log f)
  if termsOK f k && a.extra == 0 then some (a,(log f).filter material) else none

theorem noProperty {f k} (h : Applies f k) : (log f).filter material = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x i
  obtain ⟨m,q⟩ := List.mem_filter.mp i
  obtain ⟨_,_,_,_,_,obj,_,_,events⟩ := h
  have e : x.what.object = Object.service k :=
    (events x m).2.2.2.2.1.2.2.2.1.symm.trans obj
  simp [material,e] at q

theorem review_iff (f k a xs) : review f k = some (a,xs) ↔
    Applies f k ∧ (∃ n, Received f.task f.cut (log f) n ∧ Balances f.task.units n a) ∧
      a.extra = 0 ∧ xs = [] := by
  rw [←balance_iff]
  by_cases h : Applies f k
  · simp only [review,Bool.and_eq_true,terms_iff,h,true_and,beq_iff_eq,noProperty h]
    split <;> simp_all [eq_comm]
  · simp [review,terms_iff,h]

end Service

namespace Ledger
open Revision




def remittance (f : File) (x : Ticket) : Item Foundations.Remittance :=
  ⟨x.act.uid,x.act.what.forKey,x.act.time,
    ⟨x.act.what.giver,x.act.what.recipient,f.s.buyer,x.act.what.units⟩⟩

def payments (f : File) :=
  ((seen f).filter fun x => x.package.isSome).map (remittance f)

def wire (f : File) : List Life.Event :=
  ⟨f.s.origin,f.s.priceKey,f.s.concluded.day,f.s.concluded.pos,.opened⟩ ::
    (payments f).map Foundations.toLedger

def Aligned (q : Integrated.Request) (z : Integrated.Report) (f : File) :=
  let raw := q.input.story.raw
  raw.terms.debt = f.s.priceKey ∧ raw.terms.original = f.s.buyer ∧
  raw.terms.creditor = f.s.seller ∧ raw.terms.principal = f.s.price ∧
  raw.asOf = f.cut.day ∧ raw.events = wire f ∧ z.history = wire f

def aligns (q : Integrated.Request) (z : Integrated.Report) (f : File) :=
  let raw := q.input.story.raw
  raw.terms.debt == f.s.priceKey && raw.terms.original == f.s.buyer &&
  raw.terms.creditor == f.s.seller && raw.terms.principal == f.s.price &&
  raw.asOf == f.cut.day && raw.events == wire f && z.history == wire f

def together (q : Integrated.Request) (p : Integrated.Policy)
    (f : File) (s : Stock) (ds : Register) (w : Reading) (k : Key) :=
  (Integrated.evaluate q p).map fun z =>
    if aligns q z f then Parts.answer f s ds w k else none

theorem together_iff (q p f s ds w k v) : together q p f s ds w k = .ok (some v) ↔
    (∃ z, Integrated.Recorded q z ∧ z.passes p = true ∧ Aligned q z f) ∧
    k ∈ (lots f s).map Prod.fst ∧ ∃ r c, History f s r ∧
      rows f ds = [row f c] ∧ Describes f c w k v := by
  have adj : ∀ z, aligns q z f = true ↔ Aligned q z f := by
    intro z
    simp [aligns,Aligned,and_assoc]
  rw [←Parts.answer_iff]
  simp only [←and_assoc,←Integrated.graph]
  cases e : Integrated.evaluate q p <;> simp [together,e,Except.map,adj]
  split <;> simp_all [adj]

theorem alignedPayments {q z} (a : Aligned q z f) (x : Item Foundations.Remittance) :
    Foundations.toLedger x ∈ z.history ↔
      ∃ t ∈ seen f, (∃ k, t.package = some k) ∧ remittance f t = x := by
  rw [a.2.2.2.2.2.2,wire,List.mem_cons,List.mem_map]
  have inj (y : Item Foundations.Remittance) :
      Foundations.toLedger y = Foundations.toLedger x ↔ y = x := by
    rw [←Foundations.money_iff]
    simp [Foundations.toLedger,Foundations.fromLedger]
  have proj (t : Ticket) : t.package.isSome = true ↔ ∃ k, t.package = some k := by
    cases t.package <;> simp
  simp only [inj,exists_eq_right, payments,List.mem_map,List.mem_filter,proj,and_assoc]
  simp [Foundations.toLedger]

end Ledger
end Dogma.Sale.Parts
