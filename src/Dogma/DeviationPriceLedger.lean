import Dogma.DeviationBasisApply




set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice
open DeviationBasis

abbrev Stay := Option Batch.Hold

def primary (b : Bond) (xs : Batch.Entries) : Batch.Entries :=
  xs.filter fun e => !b.direct e

theorem primary_iff (b xs e) :
    e ∈ primary b xs ↔ e ∈ xs ∧ ¬ Qualifies b e := by
  simp [primary, List.mem_filter, ← direct_iff]

theorem unchanged (b a : Bond) (t : Moment) (xs : Batch.Entries) (k : b.key ≠ a.key) :
    volume a t (primary b xs) = volume a t xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold primary at *
    cases w : b.direct e with
    | false => simp [List.filter, w, volume, ih]
    | true =>
      have stop : a.direct e ≠ true := fun ok =>
        k (((direct_iff ..).mp w).2.1.symm.trans ((direct_iff ..).mp ok).2.1)
      simp [List.filter, w, volume, ih, stop]


theorem separate (xs : Batch.Entries) (a b : Bond) (x y : Item Delivery)
    (ok : Trace.Admissible xs) (i : x ∈ xs) (j : y ∈ xs)
    (p : Qualifies a x) (q : Qualifies b y) (k : a.key ≠ b.key) : x.uid ≠ y.uid := by
  intro eq
  obtain rfl := Trace.unique_id ok i j eq
  exact k (p.2.1.symm.trans q.2.1)

def request (h : Story) (s : Stay) (n : Nat) : Petition :=
  ⟨Batch.priceClaim h.order n, s⟩

def clear (h : Story) (b : Bond) (s : Stay) :=
  h.full && Batch.divisible h.order && h.order.cash.object == b.object &&
  b.key != h.order.lot.key && b.key != h.order.cash.key &&
  Trace.ordered h.point.seen &&
  s.all (fun e => !e.delivery.time.through h.cut || Batch.distinctNotice h.xs h.cut e)

def Common (h : Story) (b : Bond) (s : Stay) :=
  h.full = true ∧ Batch.divisible h.order = true ∧ h.order.cash.object = b.object ∧
  b.key ≠ h.order.lot.key ∧ b.key ≠ h.order.cash.key ∧ Trace.Admissible h.point.seen ∧
  ∀ e, s = some e → e.delivery.time.through h.cut = true →
    ∀ x ∈ h.point.seen, e.delivery.uid ≠ x.uid ∧ e.delivery.time ≠ x.time

theorem clear_iff (h b s) : clear h b s = true ↔ Common h b s := by
  cases s with
  | none => simp [clear, Common, Trace.ordered_iff, and_assoc]
  | some e =>
    cases t : e.delivery.time.through h.cut <;>
      simp [clear, Common, t, Trace.ordered_iff, Batch.distinctNotice, Story.point,
        List.all_eq_true, and_assoc]




def hearing (d : File) (h : Story) (v : Version) (b : Bond) (s : Stay) (n : Nat) :
    Option Batch.Answer := do
  if !clear h b s then none else
  let g ← basis d h.point v (court .seller)
  let o ← trialOrder d h v (request h s n)
  Batch.sue .accepted o (courtRule g) (primary b h.xs) h.cut {} (Batch.priceClaim h.order n) s



def AtTrial (h : Story) (b : Bond) (s : Stay) (n : Nat)
    (g : DeviationBasis.Ground Barrier) (o : Batch.Order) :=
    Batch.Compatible h.order (primary b h.xs) h.cut ∧
    ∃ z : Batch.Totals, Received h.order.lot h.cut h.xs z.taken ∧
      Received h.order.cash h.cut h.xs z.paid ∧
      ∃ k, Batch.reserved o (primary b h.xs) h.cut .seller s = some k ∧
        0 < n ∧ Batch.mature h.order z h.cut = true ∧ z.paid + k + n ≤ h.order.cash.units ∧
        (enact .retain g = .lift ∨ z.paid + n ≤ Batch.acceptedValue h.order z)

def Right (d : File) (h : Story) (v : Version) (b : Bond) (s : Stay) (n : Nat) :=
  Common h b s ∧
  ∃ g, Based d h.point v (court .seller) g ∧
  ∃ o, InForce d h v (request h s n) o ∧
    AtTrial h b s n g o

private theorem permission (h : Story) (b : Bond) (s : Stay) (n : Nat) (g : DeviationBasis.Ground Barrier)
    (law : Rules) (a : Common h b s) :
    let o := {h.order with rules := law}
    Batch.sue .accepted o (courtRule g) (primary b h.xs) h.cut {} (Batch.priceClaim h.order n) s =
        some .pass ↔
    AtTrial h b s n g o := by
  intro o
  have lot := unchanged b h.order.lot h.cut h.xs a.2.2.2.1
  have cash := unchanged b h.order.cash h.cut h.xs a.2.2.2.2.1
  have amounts (z : Batch.Totals) :
      Batch.totals o (primary b h.xs) h.cut = some z ↔
      Batch.Compatible h.order (primary b h.xs) h.cut ∧
      Received h.order.lot h.cut h.xs z.taken ∧ Received h.order.cash h.cut h.xs z.paid := by
    rw [Batch.totals_iff, ← received_iff, ← received_iff, ← received_iff, ← received_iff,
      ← lot, ← cash]
    rfl
  constructor
  · intro passed
    obtain ⟨_,_,z,book,k,hold,_⟩ := (Batch.sue_iff ..).mp passed
    have q := (Batch.totals_iff ..).mpr book
    obtain ⟨ok,l,c⟩ := (amounts z).mp q
    exact ⟨ok,z,l,c,k,hold,(price_iff o _ z _ g n s k q a.2.1 hold).mp passed⟩
  · rintro ⟨ok,z,l,c,k,hold,x⟩
    exact (price_iff o _ z _ g n s k ((amounts z).mpr ⟨ok,l,c⟩) a.2.1 hold).mpr x

theorem hearing_iff (d h v b s n) :
    hearing d h v b s n = some .pass ↔ Right d h v b s n := by
  cases ok : clear h b s with
  | false => simp [hearing, Right, ← clear_iff, ok]
  | true =>
    have a := (clear_iff ..).mp ok
    simp only [hearing, ok, Bool.not_true, if_false, bind, Option.bind_eq_some,
      basis_iff, trialOrder_iff, Right, a, true_and]
    apply exists_congr
    intro g
    apply and_congr_right
    intro _
    apply exists_congr
    intro o
    apply and_congr_right
    rintro (⟨_,rfl⟩ | ⟨_,u,_,rfl⟩)
    · exact permission h b s n g h.order.rules a
    · exact permission h b s n g (project u .suspend) a

theorem priceBound (d h v b s n) (p : Right d h v b s n) :
    0 < n ∧ volume h.order.cash h.cut h.xs + n ≤ h.order.cash.units := by
  obtain ⟨_,_,_,_,_,_,_,_,paid,_,_,pos,_,bound,_⟩ := p
  rw [(received_iff ..).mpr paid]
  exact ⟨pos, by omega⟩



theorem differentIds (d h v b s n) (p : Right d h v b s n)
    (x y : Item Delivery) (i : x ∈ h.point.seen) (j : y ∈ h.point.seen)
    (u : Qualifies b x) (w : Qualifies h.order.cash y) : x.uid ≠ y.uid :=
  separate _ _ _ _ _ p.1.2.2.2.2.2.1 i j u w p.1.2.2.2.2.1

theorem originalHearing (d h v b s n) (ok : Common h b s) (same : primary b h.xs = h.xs) :
    hearing d h v b s n = DeviationBasis.hearing d h v (request h s n) := by
  have valid := (Bool.and_eq_true ..).mp ok.1
  simp only [hearing, DeviationBasis.hearing, (clear_iff ..).mpr ok, valid.1,
    Bool.not_true, if_false, same]
  rfl




def Initially (h : Story) (b : Bond) (s : Stay) (o : Batch.Order) :=
  ∀ e, s = some e → e.delivery.time.through h.cut = true →
    directed o.cash e.delivery h.cut = true ∧
    ∃ k, Batch.limitAt o (primary b h.xs) e.delivery.time = some k ∧
      0 < e.amount ∧ e.amount ≤ k

theorem released (d h v b s n o) (a : Common h b s)
    (ord : InForce d h v (request h s n) o)
    (book : Batch.Compatible h.order (primary b h.xs) h.cut)
    (due : h.order.due.earlier h.cut = true)
    (full : Received h.order.lot h.cut h.xs h.order.lot.units)
    (initial : Initially h b s o) :
    Batch.reserved o (primary b h.xs) h.cut .seller s = some 0 := by
  have got : volume h.order.lot h.cut (primary b h.xs) = h.order.lot.units :=
    (unchanged _ _ _ _ a.2.2.2.1).trans ((received_iff ..).mpr full)
  have now (law : Rules) :
      Batch.limitAt {h.order with rules := law} (primary b h.xs) h.cut = some 0 := by
    let z := Batch.Totals.mk h.order.lot.units (volume h.order.cash h.cut (primary b h.xs))
    have q : Batch.totals {h.order with rules := law} (primary b h.xs) h.cut = some z :=
      (Batch.totals_iff ..).mpr ⟨book,(received_iff ..).mp got,(received_iff ..).mp rfl⟩
    have div : Batch.divisible {h.order with rules := law} = true := a.2.1
    simp [Batch.limitAt,Batch.view,q,Batch.protect,div,Batch.mature,due,z,Batch.Order.lot]
  have stop : Batch.sideLimit o (primary b h.xs) h.cut .seller = some 0 := by
    rcases ord with ⟨_,rfl⟩ | ⟨_,u,_,rfl⟩
    · exact now h.order.rules
    · exact now (project u .suspend)
  cases s with
  | none => rfl
  | some e =>
    cases t : e.delivery.time.through h.cut with
    | false => simp [Batch.reserved,t]
    | true =>
      obtain ⟨sentTo,k,limit,pos,le⟩ := initial e rfl t
      refine (Batch.reserved_iff _ _ _ _ _ _ t).mpr
        ⟨?_,sentTo,k,0,limit,stop,pos,le,by simp⟩
      simp only [Batch.distinctNotice,List.all_eq_true,Bool.and_eq_true,bne_iff_ne]
      intro x i
      obtain ⟨j,t'⟩ := List.mem_filter.mp i
      exact a.2.2.2.2.2.2 e rfl t x (List.mem_filter.mpr ⟨((primary_iff ..).mp j).1,t'⟩)




theorem cured_iff (d h v b s n g o) (a : Common h b s)
    (why : Based d h.point v (court .seller) g)
    (ord : InForce d h v (request h s n) o)
    (book : Batch.Compatible h.order (primary b h.xs) h.cut)
    (due : h.order.due.earlier h.cut = true)
    (full : Received h.order.lot h.cut h.xs h.order.lot.units)
    (initial : Initially h b s o) :
    Right d h v b s n ↔ 0 < n ∧ volume h.order.cash h.cut h.xs + n ≤ h.order.cash.units := by
  constructor
  · exact priceBound d h v b s n
  · rintro ⟨pos,le⟩
    let z := Batch.Totals.mk h.order.lot.units (volume h.order.cash h.cut h.xs)
    have noneLeft := released d h v b s n o a ord book due full initial
    refine ⟨a,g,why,o,ord,book,z,full,(received_iff ..).mp rfl,0,noneLeft,pos,?_,?_,.inr ?_⟩
    · simp [Batch.mature,due,z]
    · exact le
    · have units := book.1.2.2.2.2.2
      rw [units] at le
      exact le

end Dogma.Exchange.DeviationPrice
