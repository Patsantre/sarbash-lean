import Dogma.PartialDestinationChoice
import Dogma.CoverageLimit
import Dogma.PriorityOrder



set_option autoImplicit false
namespace Dogma.Personal.Cash.PartialDestination
open Destination
open Obligations.Surety (PrincipalParts)

def first (i v s) := Destination.settle i.cash <$> choose i v s


theorem first_iff (i v s a xs q) :
    first i v s = some (.recorded a xs q) ↔
      Facts i ∧ ∃ ys, Decision i v s (.target a ys) ∧
        Proper (min i.cash.units (principal ys)) ys xs ∧ q + spent xs = i.cash.units := by
  rw [first,Option.map_eq_some]
  change (∃ z, choose i v s = some z ∧ Destination.settle i.cash z = .recorded a xs q) ↔ _
  simp only [decision_iff,Destination.settle_iff]
  constructor
  · rintro ⟨_,⟨h,d⟩,ys,rfl,g,t⟩
    exact ⟨h,ys,d,g,t⟩
  · rintro ⟨h,ys,d,g,t⟩
    exact ⟨_,⟨h,d⟩,ys,rfl,g,t⟩

theorem single_iff (i v s a e n q) :
    first i v s = some (.recorded a [⟨e,n⟩] q) ↔
    choose i v s = some (.target a [e]) ∧ n = min i.cash.units e.bond.units ∧
      q = i.cash.units - e.bond.units := by
  rw [first_iff]
  constructor
  · rintro ⟨h,ys,d,g,t⟩
    obtain ⟨cost,aligned,_⟩ := full_cost _ _ _ ((divide_iff ..).mpr g)
    simp only [List.map_cons,List.map_nil] at aligned
    subst ys
    simp only [spent,principal,Nat.add_zero] at cost t
    exact ⟨(decision_iff ..).mpr ⟨h,d⟩,cost,by omega⟩
  · rintro ⟨sel,rfl,rfl⟩
    obtain ⟨h,d⟩ := (decision_iff ..).mp sel
    have avail := Destination.selected (policy v i) i.cash i.debts s usual
    rw [((choose_iff ..).mp sel).2] at avail
    have fromList : From i.debts [e] := avail
    have pos := (h.pool.2.2.2 e (fromList.subset e (by simp))).2.1
    refine ⟨h,[e],d,?_,?_⟩
    · simp only [Proper,principal,Nat.add_zero]
      exact ⟨pos,Nat.min_le_right ..,.cons rfl .nil⟩
    · simp only [spent,Nat.add_zero]; omega

theorem designation_iff (i v m e n q) :
    first i v (.only m) = some (.recorded .appointed [⟨e,n⟩] q) ↔
    Facts i ∧ Directed i v m e ∧ n = min i.cash.units e.bond.units ∧
      q = i.cash.units - e.bond.units := by
  rw [single_iff,named_iff,and_assoc]

theorem silence_iff (i e n q) :
    first i .article .absent = some (.recorded .unsecured [⟨e,n⟩] q) ↔
    Facts i ∧ Lone i e ∧ n = min i.cash.units e.bond.units ∧
      q = i.cash.units - e.bond.units := by
  rw [single_iff,unique_iff,and_assoc]

structure Outcome where
  book : Destination.Result
  rest : PrincipalParts

def onAnchor (i : Input) (r : Destination.Result) :=
  credited r.rows i.anchor.bond.key

def initial (i : Input) : PrincipalParts := ⟨covered i,i.balance.due-covered i⟩

def detail (i : Input) (r : Destination.Result) : Outcome :=
  ⟨r,Cash.left (initial i) (onAnchor i r)⟩

def post (i : Input) (v : Reading) (s : Signal) : Option Outcome :=
  if check i then some (detail i (report (policy v i) i.cash i.debts s usual)) else none


def Split (n c x : Nat) (z : PrincipalParts) :=
  ∃ f b, f = min (n-c) x ∧ f+b = x ∧ z.unsecured+f = n-c ∧ z.secured+b = c

theorem split_iff (n c x : Nat) (z : PrincipalParts) (cap : c ≤ n) (paid : x ≤ n) :
    Cash.left ⟨c,n-c⟩ x = z ↔ Split n c x z := by
  have a := (Cash.payment ⟨c,n-c⟩ x).1
  have b := (Cash.payment ⟨c,n-c⟩ x).2.1
  dsimp only at a b
  constructor
  · rintro rfl
    exact ⟨min (n-c) x,x-(n-c),rfl,by omega,by omega,by omega⟩
  · rintro ⟨f,g,h,j,k,l⟩
    have eq (p q : PrincipalParts) (s : p.secured=q.secured) (u : p.unsecured=q.unsecured) :
        p=q := by cases p; cases q; simp_all
    apply eq <;> omega

theorem amount_le (i v s) (h : Facts i) (e : Entry) (m : e ∈ i.debts) :
    credited (report (policy v i) i.cash i.debts s usual).rows e.bond.key ≤ e.bond.units := by
  let xs := (report (policy v i) i.cash i.debts s usual).rows
  have sub := once (policy v i) i.cash i.debts s usual h.pool
  by_cases found : ∃ a ∈ xs, a.entry.bond.key = e.bond.key
  · obtain ⟨a,mem,k⟩ := found
    have id := h.pool.2.2.1.key (sub.subset a.entry (List.mem_map.mpr ⟨a,mem,rfl⟩)) m k
    rw [← id,accurate sub.unique a mem]
    exact (conservation ..).2 a mem
  · have empty : xs.filter (fun a => a.entry.bond.key == e.bond.key) = [] := by
      rw [List.filter_eq_nil]
      intro a mem k
      exact found ⟨a,mem,(beq_iff_eq ..).mp k⟩
    change spent (xs.filter (fun a => a.entry.bond.key == e.bond.key)) ≤ _
    rw [empty,spent]
    exact Nat.zero_le _



def Permitted (i : Input) (v : Reading) (s : Signal) (o : Outcome) :=
  Facts i ∧ (∃ z, Decision i v s z ∧
    PathOf (policy v i) usual i.debts.length i.cash i.debts z o.book) ∧
    Split i.balance.due (covered i) (onAnchor i o.book) o.rest

theorem posted_iff (i v s o) : post i v s = some o ↔ Permitted i v s o := by
  have route (h : Facts i) (r : Destination.Result) :
      (∃ z, Decision i v s z ∧
        PathOf (policy v i) usual i.debts.length i.cash i.debts z r) ↔
      report (policy v i) i.cash i.debts s usual = r := by
    rw [whole_report]
    constructor
    · rintro ⟨z,g,j⟩
      rw [((choose_iff ..).mp ((decision_iff ..).mpr ⟨h,g⟩)).2]
      exact j
    · intro a
      exact ⟨_,((decision_iff ..).mp ((choose_iff ..).mpr ⟨h,rfl⟩)).2,a⟩
  have bound (h : Facts i) :
      onAnchor i (report (policy v i) i.cash i.debts s usual) ≤ i.balance.due := by
    rw [h.size]
    exact amount_le _ _ _ h i.anchor h.member.1
  unfold post
  split
  · rename_i ok
    have h := (check_iff i).mp ok
    constructor
    · rintro eq
      cases Option.some.inj eq
      exact ⟨h,(route h _).mpr rfl,(split_iff _ _ _ _ (cap_le i) (bound h)).mp rfl⟩
    · rcases o with ⟨r,p⟩
      rintro ⟨_,g,j⟩
      have eq := (route h r).mp g
      subst r
      have q := (split_iff _ _ _ _ (cap_le i) (bound h)).mpr j
      change Cash.left (initial i) _ = p at q
      subst p
      rfl
  · rename_i bad
    exact ⟨(fun g => by cases g),fun f => (bad ((check_iff i).mpr f.1)).elim⟩

variable {i : Input} {v : Reading} {s : Signal} {o : Outcome}

theorem realized (h : post i v s = some o) :
    Facts i ∧ o = detail i (report (policy v i) i.cash i.debts s usual) := by
  have f := ((posted_iff ..).mp h).1
  rw [post,if_pos ((check_iff i).mpr f)] at h
  exact ⟨f,(Option.some.inj h).symm⟩

theorem balance (h : post i v s = some o) :
    spent o.book.rows + o.book.held = i.cash.units ∧
    From i.debts (o.book.rows.map Share.entry) ∧
    ∀ e ∈ i.debts, credited o.book.rows e.bond.key ≤ e.bond.units := by
  obtain ⟨f,rfl⟩ := realized h
  exact ⟨(conservation (policy v i) i.cash i.debts s usual).1,
    once _ _ _ _ _ f.pool,amount_le _ _ _ f⟩

def otherPaid (i : Input) (r : Destination.Result) :=
  spent (r.rows.filter fun a => a.entry.bond.key != i.anchor.bond.key)

private theorem partition (xs : List Share) (k : Key) :
    credited xs k + spent (xs.filter fun a => a.entry.bond.key != k) = spent xs := by
  unfold credited
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases key : a.entry.bond.key = k
    · simp [List.filter_cons,key,spent,Nat.add_assoc,ih]
    · simp [List.filter_cons,key,spent]
      omega



theorem no_double (h : post i v s = some o) :
    let f := i.balance.due - covered i - o.rest.unsecured
    let b := covered i - o.rest.secured
    f = min (i.balance.due-covered i) (onAnchor i o.book) ∧
    f + b = onAnchor i o.book ∧
    f + b + otherPaid i o.book + o.book.held = i.cash.units ∧
    o.rest.secured + o.rest.unsecured + onAnchor i o.book = i.balance.due ∧
    Unique (o.book.rows.map Share.entry) := by
  obtain ⟨cost,sub,_⟩ := balance h
  obtain ⟨f,b,free,used,res,cap⟩ := ((posted_iff ..).mp h).2.2
  have part : onAnchor i o.book + otherPaid i o.book = spent o.book.rows :=
    partition _ _
  have bound := cap_le i
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega,sub.unique⟩

theorem remaining_iff (h : post i v s = some o) (k : Nat) :
    o.rest.secured = k ↔ Keep i.balance.due (covered i) (onAnchor i o.book) k := by
  obtain ⟨_,rfl⟩ := realized h
  exact Cash.exact _ _ _ _ (cap_le i)

theorem untouched_iff (h : post i v s = some o) :
    o.rest.secured = covered i ↔ onAnchor i o.book ≤ i.balance.due - covered i := by
  rw [remaining_iff h,Limit.before _ _ _ (cap_le i) (realized h).1.positive]

theorem maximal (h : post i v s = some o) (k : Nat) :
    o.rest.secured = k ↔
      Limit.Possible i.balance.due (covered i) (onAnchor i o.book) k ∧
      ∀ y, Limit.Possible i.balance.due (covered i) (onAnchor i o.book) y → y ≤ k := by
  rw [remaining_iff h,Limit.maximum _ _ _ _ (cap_le i)]



theorem before_covered (h : post i .context .absent = some o)
    (paid : 0 < onAnchor i o.book) (u : Entry) (mem : u ∈ front i.debts) :
    credited o.book.rows u.bond.key = u.bond.units := by
  obtain ⟨f,rfl⟩ := realized h
  obtain ⟨m,ne⟩ := (free_iff f u).mp mem
  have free : u.secured = false := Bool.eq_false_iff.mpr fun yes =>
    ne (congrArg (fun e : Entry => e.bond.key) ((f.only m).mp yes))
  let r := report (policy .context i) i.cash i.debts .absent usual
  have found : ∃ a ∈ r.rows, a.entry.bond.key = i.anchor.bond.key := by
    have member : ∃ a, a ∈ r.rows.filter (fun a => a.entry.bond.key == i.anchor.bond.key) := by
      change 0 < spent (r.rows.filter (fun a => a.entry.bond.key == i.anchor.bond.key)) at paid
      cases g : r.rows.filter (fun a => a.entry.bond.key == i.anchor.bond.key) with
      | nil => rw [g,spent] at paid; omega
      | cons a xs => exact ⟨a,by simp⟩
    simpa only [List.mem_filter,beq_iff_eq] using member
  obtain ⟨a,x,k⟩ := found
  have sub := once (policy .context i) i.cash i.debts .absent usual f.pool
  have id := f.pool.2.2.1.key (sub.subset a.entry (List.mem_map.mpr ⟨a,x,rfl⟩)) f.member.1 k
  exact Order.honored (policy .context i) i.cash i.debts usual rfl rfl f.pool a x u m
    (Or.inl ⟨free,by rw [id]; exact f.member.2⟩)

theorem halt {w : Problem} (g : choose i v s = some (.stop w)) :
    post i v s = some (detail i ⟨[],[],some w,i.cash.units⟩) := by
  obtain ⟨h,eq⟩ := (choose_iff ..).mp g
  rw [post,if_pos ((check_iff ..).mpr h),report,eq]
  have pos := h.pool.2.1
  cases len : i.debts.length with
  | zero => rw [len] at pos; omega
  | succ => rfl

theorem conflict (h : Facts i) (v s) (bad : ¬ Reception s) :
    post i v s = some (detail i ⟨[],[],some .contradiction,i.cash.units⟩) :=
  halt ((conflict_iff ..).mpr ⟨h,bad⟩)

theorem finish {a : Cause} {xs : List Share} (g : first i v s = some (.recorded a xs 0)) :
    post i v s = some (detail i ⟨xs,[a],none,0⟩) := by
  obtain ⟨h,ys,d,w,eq⟩ := (first_iff ..).mp g
  have sel := ((choose_iff ..).mp ((decision_iff ..).mpr ⟨h,d⟩)).2
  have done : Destination.settle i.cash (.target a ys) = .recorded a xs 0 :=
    (Destination.settle_iff ..).mpr ⟨ys,rfl,w,eq⟩
  rw [post,if_pos ((check_iff ..).mpr h),report,sel]
  have pos := h.pool.2.1
  cases len : i.debts.length with
  | zero => rw [len] at pos; omega
  | succ => rw [run,done]; rfl


def compareReadings (i : Input) (s : Signal) (a b : Reading) :=
  (post i a s, post i b s)

theorem alternatives_iff (i s a b x y) :
    compareReadings i s a b = (some x,some y) ↔ Permitted i a s x ∧ Permitted i b s y := by
  simp only [compareReadings,Prod.mk.injEq,posted_iff]




def principalAccount (i : Input) : Destination.Account :=
  ⟨i.anchor,⟨0,0,i.balance.due,0⟩,none⟩

theorem principal_iff (h : post i v s = some o) (z : Components.Parts) :
    inAccount .fixedLast i.debts (policy v i) i.cash s usual (principalAccount i) = some z ↔
    o.book.unresolved = none ∧ z = ⟨0,0,o.rest.secured + o.rest.unsecured,0⟩ := by
  obtain ⟨f,eq⟩ := realized h
  obtain ⟨_,_,_,_,_,_,_,_,basis,_⟩ := (Designation.attachment ..).mp f.attached
  have money : i.anchor.bond.object = .money i.balance.currency := by
    rw [f.identified]
    exact (basis f.capital).2.1
  have ok : Destination.valid i.debts (principalAccount i) = true := by
    simp [Destination.valid,principalAccount,List.any_eq_true,f.member.1,
      Components.Parts.total,f.size,money,Foreign.money_iff]
  have sum := (no_double h).2.2.2.1
  have same : report (policy v i) i.cash i.debts s usual = o.book := by rw [eq]; rfl
  have rest : Amount.remains {} ⟨0,0,i.balance.due,0⟩ (onAnchor i o.book) =
      ⟨0,0,o.rest.secured + o.rest.unsecured,0⟩ := by
    simp only [Amount.remains,Amount.same_order,Amount.rest,Components.distribute,
      Components.Parts.mk.injEq]
    exact ⟨by omega,by omega,by omega,by omega⟩
  unfold inAccount
  rw [same]
  dsimp only
  rw [ok]
  change (if (true && o.book.unresolved.isNone) then
    some (Amount.remains {} ⟨0,0,i.balance.due,0⟩ (onAnchor i o.book)) else none) = some z ↔ _
  rw [rest]
  cases o.book.unresolved <;> simp [eq_comm]

end Dogma.Personal.Cash.PartialDestination
