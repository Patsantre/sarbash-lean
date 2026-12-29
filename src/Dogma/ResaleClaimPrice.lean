import Dogma.ReplaceDifference




set_option autoImplicit false
namespace Dogma.Injury.Replace.ResaleClaim
open Units (File credit rest)

inductive Side where | buyer | seller deriving DecidableEq, Repr

def rule : Request := ⟨.quotation,.subsequent,.full,.rest,.group⟩





def matchesDeal (v : Side) (c : Contract) (d : NewDeal) (u s : Moment) :=
  match v with
  | .buyer => alternative .subsequent c d u s
  | .seller =>
    let b := c.duty
    alternative .subsequent {c with duty:={b with debtor:=b.creditor,creditor:=b.debtor}}
      {d with victim:=d.seller,seller:=d.victim} u s

theorem sellerParties (c d u s) : matchesDeal .seller c d u s=true ↔
    d.source=c.duty.key ∧ d.contract≠c.duty.deal ∧ d.seller=c.duty.debtor ∧
    d.victim≠d.seller ∧ d.victim≠c.duty.creditor ∧ d.currency=c.currency ∧
    0<d.qty ∧ d.qty≤c.duty.units ∧ d.replaces=.yes ∧ d.comparable=.yes ∧
    d.agreed.through u=true ∧ d.agreed.through d.known=true ∧ d.known.through s=true ∧
    c.stopped.through d.agreed=true ∧ d.oldDeal=c.duty.deal ∧
    d.before=c.duty.object ∧ alike d.before d.product=true := by
  simp only [matchesDeal,concrete,whenMade]

def spread (v : Side) (n old now : Nat) :=
  gap (match v with | .buyer => .buyer | .seller => .seller) (n*old) (n*now) 0

def shortfall (v : Side) (old now : Nat) :=
  match v with | .buyer => now-old | .seller => old-now

theorem perUnit (v n a b) : spread v n a b=n*shortfall v a b := by
  cases v <;> simp [spread,gap,shortfall,Nat.mul_sub_left_distrib]

theorem loss (n a b : Nat) (pos : 0<n) :
    (0<spread .seller n a b ↔ b<a) ∧ (0<spread .buyer n a b ↔ a<b) ∧
    (spread .seller n a b=0 ∨ spread .buyer n a b=0) := by
  simp only [perUnit,shortfall]
  by_cases h : b<a
  · simp [h,Nat.not_lt.mpr (Nat.le_of_lt h),Nat.sub_eq_zero_of_le (Nat.le_of_lt h),
      Nat.mul_pos pos (Nat.sub_pos_of_lt h)]
  have l := Nat.le_of_not_lt h
  simp only [Nat.sub_eq_zero_of_le l,Nat.mul_zero]
  by_cases k : a<b
  · simp [h,k,Nat.mul_pos pos (Nat.sub_pos_of_lt k)]
  simp [h,k,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt k)]

def ready (f : File) :=
  Units.admissible f && supported .quotation (rest f) &&
    history (rest f) f.cut f.seen && test (rest f)


def Foundation (f : File) : Prop :=
  let c := f.original
  c.venue.claim=c.duty ∧ Trace.Admissible f.records ∧
  (∀ p ∈ f.records, Qualifies c.duty p → c.venue.born.through p.time=true) ∧
  credit f<c.duty.units ∧ supported .quotation (rest f)=true ∧
  history (rest f) f.cut f.seen=true ∧ c.early=true ∧ c.caused=.yes ∧
  ∃ t, c.incident=some t ∧ c.venue.born.through t=true ∧ t.through c.stopped=true

theorem ready_iff (f) : ready f=true ↔ Foundation f := by
  have valid (p : Item Delivery) :
      (!f.original.duty.direct p || f.original.venue.born.through p.time)=true ↔
      (Qualifies f.original.duty p → f.original.venue.born.through p.time=true) := by
    rw [← direct_iff]
    cases f.original.duty.direct p <;> simp
  have orig : test (rest f)=test f.original := rfl
  simp only [ready,Foundation,Units.admissible,orig,origin,Bool.and_eq_true,beq_iff_eq,
    Trace.ordered_iff,List.all_eq_true,valid,decide_eq_true_eq,and_assoc]

def value (v : Side) (f : File) (a : Access) (qs : List Spot) : List Report :=
  if ready f then
    let c := rest f
    match a with
    | .agreed d =>
      if matchesDeal v c d f.cut f.seen && d.qty==c.duty.units then
        [⟨d.qty,0,0,spread v d.qty c.each d.each,none⟩]
      else []
    | .absent => (current c f.seen qs none).map fun i =>
        ⟨0,c.duty.units,0,spread v c.duty.units c.each i.price,some i⟩
    | .uncertain => []
  else []

def Full (v : Side) (f : File) (d : NewDeal) : Prop :=
  Foundation f ∧ matchesDeal v (rest f) d f.cut f.seen=true ∧
    credit f+d.qty=f.original.duty.units

theorem agreed_iff (v f d qs z) : z ∈ value v f (.agreed d) qs ↔
    Full v f d ∧ z=⟨d.qty,0,0,d.qty*shortfall v f.original.each d.each,none⟩ := by
  simp only [value,Price.on,List.mem_cons,List.not_mem_nil,or_false,Bool.and_eq_true,beq_iff_eq,perUnit,
    Full,ready_iff,and_assoc]
  apply and_congr_right
  intro h
  have lt := h.2.2.2.1
  have eq : d.qty=(rest f).duty.units ↔ credit f+d.qty=f.original.duty.units := by
    change d.qty=f.original.duty.units-credit f ↔ _
    omega
  rw [eq]
  rfl

theorem market_iff (v f qs z) : z ∈ value v f .absent qs ↔
    Foundation f ∧ ∃ i ∈ current (rest f) f.seen qs none,
      z=⟨0,f.original.duty.units-credit f,0,
        (f.original.duty.units-credit f)*shortfall v f.original.each i.price,some i⟩ := by
  simp only [value,Price.on,ready_iff,List.mem_map,perUnit]
  apply and_congr_right
  intro _
  apply exists_congr
  intro _
  exact and_congr Iff.rfl eq_comm

theorem unknown (v f qs) : value v f .uncertain qs=[] := by simp [value]

theorem noMarket (v f d qs qs') :
    value v f (.agreed d) qs=value v f (.agreed d) qs' := rfl




theorem originalBuyer (x : Contract) (y : NewDeal) (u s : Moment)
    (h : y.qty=x.duty.units) (qs remote z) :
    z ∈ run rule x u s (.agreed y) qs remote ↔
    supported .quotation x=true ∧ history x u s=true ∧ test x=true ∧
    alternative .subsequent x y u s=true ∧
    z=⟨y.qty,0,0,y.qty*(y.each-x.each),none⟩ := by
  rw [run,Price.on]
  change (supported .quotation x && history x u s)=true ∧ _ ↔ _
  rw [Bool.and_eq_true,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have iso : isolated rule x u s (.agreed y) =
      if test x && alternative .subsequent x y u s then some (y.qty,y.qty*y.each)
      else none := by simp [isolated,rule]
  rw [iso]
  by_cases k : (test x && alternative .subsequent x y u s)=true
  · rw [if_pos k]
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp k
    simp [a,b,useMarket,h,calculate,gap,Nat.mul_sub_left_distrib]
  · rw [if_neg k]
    simp only [Bool.and_eq_true] at k
    simp only [List.not_mem_nil,false_iff]
    exact fun w => k ⟨w.1,w.2.1⟩

theorem originalDeal (f : File) (d : NewDeal) (qs remote)
    (h : d.qty=(rest f).duty.units) :
    value .buyer f (.agreed d) qs=Units.select f rule (.agreed d) qs remote := by
  have iso : isolated rule (rest f) f.cut f.seen (.agreed d) =
      if test (rest f) && alternative .subsequent (rest f) d f.cut f.seen then
        some (d.qty,d.qty*d.each) else none := by simp [isolated,rule]
  unfold Units.select run
  simp only [iso,value,ready,matchesDeal,show rule.reading=Reading.quotation from rfl,
    beq_iff_eq,Bool.and_eq_true]
  by_cases a : Units.admissible f=true
  · by_cases b : supported .quotation (rest f)=true ∧ history (rest f) f.cut f.seen=true
    · obtain ⟨p,q⟩ := b
      by_cases t : test (rest f)=true
      · by_cases j : alternative .subsequent (rest f) d f.cut f.seen=true <;>
          simp [a,p,q,t,j,useMarket,h,calculate,spread]
      simp [a,p,q,t]
    simp only [a,true_and,if_true,if_neg b]
    exact if_neg (fun g => b g.1)
  simp [a]

private theorem mapEq {α β : Type} (xs : List α) (g k : α → β)
    (h : ∀ x ∈ xs, g x=k x) : xs.map g=xs.map k := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.map_cons,h a (by simp),ih (fun x p => h x (by simp [p]))]

theorem originalMarket (f : File) (qs) :
    value .buyer f .absent qs=Units.select f rule .absent qs none := by
  unfold Units.select run
  have iso : isolated rule (rest f) f.cut f.seen .absent =
      if test (rest f) then some (0,0) else none := by rfl
  simp only [iso,value,ready,show rule.reading=Reading.quotation from rfl,Bool.and_eq_true]
  by_cases a : Units.admissible f=true
  · by_cases b : supported .quotation (rest f)=true ∧ history (rest f) f.cut f.seen=true
    · obtain ⟨p,q⟩ := b
      by_cases t : test (rest f)=true
      · have lt : credit f<f.original.duty.units := of_decide_eq_true ((Bool.and_eq_true ..).mp a).2
        have pos : 0<(rest f).duty.units := Nat.sub_pos_of_lt lt
        have yes : useMarket rule (rest f) 0=true := by simp [useMarket,rule,pos]
        simp only [a,p,q,t,true_and,if_true,yes]
        apply mapEq
        intro i hi
        obtain ⟨_,loc|⟨_,bad,_⟩⟩ := spotOrigin _ _ _ _ _ _ (currentOrigin _ _ _ _ _ hi).2
        · simp [spread,calculate,rule,sum,loc.2]
        contradiction
      simp [a,p,q,t]
    simp only [a,true_and,if_true,if_neg b]
    exact if_neg (fun g => b g.1)
  simp [a]

theorem buyer_eq (f a qs)
    (h : ∀ d, a=Access.agreed d → d.qty=(rest f).duty.units) :
    value .buyer f a qs=Units.select f rule a qs none := by
  cases a with
  | absent => exact originalMarket ..
  | uncertain => rw [unknown,Units.noInference]
  | agreed d => exact originalDeal _ _ _ _ (h d rfl)

end Dogma.Injury.Replace.ResaleClaim
