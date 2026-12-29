import Dogma.ChildPriceGrounds



set_option autoImplicit false
namespace Dogma.Plural.Farm.ChildPrice
open Mandate (Cash)

structure Case where
  sale : Sale
  who : Seller
  rule : Choice.Rule
  inventory : Inventory
  deriving Repr, DecidableEq



def table (s : Sale) : Choice.Rule → Option Table
  | .equal => allocation s.file .holders none
  | .named rows => allocation s.file .holders (some rows)
  | _ => none

def Agreed (s : Sale) (r : Choice.Rule) (rows : Table) :=
  (r = .equal ∧ Agrees s.file .holders none rows) ∨
  ∃ ys, r = .named ys ∧ Agrees s.file .holders (some ys) rows

theorem table_iff (s r rows) : table s r = some rows ↔ Agreed s r rows := by
  cases r <;> simp [table,Agreed,allocation_iff]

theorem shape {s r rows} (h : Agreed s r rows) :
    ∃ a b, rows = [(s.parent,a),(s.child,b)] ∧ a+b = s.price := by
  have d : Division s.file .holders rows := by
    rcases h with ⟨_,z⟩|⟨_,_,z⟩ <;> exact z.1
  have k : rows.map Prod.fst = [s.parent,s.child] := d.2.1
  have u : sum rows = s.price := d.2.2
  match rows with
  | [(i,a),(j,b)] =>
    simp at k
    exact ⟨a,b,by rw [k.1,k.2],by simpa [sum] using u⟩
  | [] | [_] | _::_::_::_ => simp at k

def orient (p : Seller) (a b : Nat) :=
  match p with | .father => (a,b) | .son => (b,a)

def portions (c : Case) : Option (Nat × Nat) :=
  match table c.sale c.rule with
  | some [(_,a),(_,b)] => some (orient c.who a b)
  | _ => none

def Shares (c : Case) (x y : Nat) :=
  ∃ a b, Agreed c.sale c.rule [(c.sale.parent,a),(c.sale.child,b)] ∧
    orient c.who a b = (x,y)

theorem portions_iff (c x y) : portions c = some (x,y) ↔ Shares c x y := by
  constructor
  · cases h : table c.sale c.rule with
    | none => simp [portions,h]
    | some rows =>
      obtain ⟨a,b,rfl,_⟩ := shape ((table_iff ..).mp h)
      simp only [portions,h,Option.some.injEq]
      exact fun d => ⟨a,b,(table_iff ..).mp h,d⟩
  · rintro ⟨a,b,h,k⟩
    simp [portions,(table_iff ..).mpr h,k]

theorem total {c x y} (h : Shares c x y) : x+y = c.sale.price := by
  obtain ⟨a,b,g,d⟩ := h
  obtain ⟨i,j,e,u⟩ := shape g
  simp at e
  cases v : c.who <;> simp [v,orient] at d <;> omega

theorem default_halves {c : Case} (r : c.rule = .equal) {t} (h : Adults c.sale t)
    (x y) : portions c = some (x,y) ↔ x = y ∧ x+y = c.sale.price := by
  rw [portions_iff]
  constructor
  · intro k
    refine ⟨?_,total k⟩
    obtain ⟨a,b,u,e⟩ := k
    rcases u with ⟨_,_,j⟩|⟨_,d,_⟩
    · rcases j with w|⟨_,n,_,w⟩
      · contradiction
      have ab : [(c.sale.parent,n),(c.sale.child,n)] =
          [(c.sale.parent,a),(c.sale.child,b)] := w
      cases v : c.who <;> simp [v,orient] at e <;> simp at ab <;> omega
    · rw [r] at d; contradiction
  · rintro ⟨rfl,m⟩
    refine ⟨x,x,.inl ⟨r,⟨h.2.2.2,rfl,?_⟩,.inr ⟨rfl,x,?_,rfl⟩⟩,?_⟩
    · change x+(x+0) = c.sale.price
      omega
    · change x*2 = c.sale.price
      omega
    · cases c.who <;> rfl



theorem ownClaims {c x y} (h : Shares c x y) :
    ∃ rows, Agreed c.sale c.rule rows ∧ (c.sale.name c.who,x) ∈ rows ∧
      (c.sale.name c.who.other,y) ∈ rows := by
  obtain ⟨a,b,u,e⟩ := h
  refine ⟨_,u,?_⟩
  cases v : c.who <;> simp [v,orient] at e <;>
    simp [Seller.other,Sale.name,e.1,e.2]

def Certain (c : Case) (t : Moment) (a : Act) (b : Bool) :=
  let q := question c.sale c.who a
  Adults c.sale t ∧
    if b then ¬ Witness c.inventory .any q t .conflict ∧ Witness c.inventory .any q t .yes
    else Complete c.inventory .any q t ∧ NothingElse c.inventory .any q t

def established (c : Case) (t : Moment) (a : Act) : Option Bool :=
  match power c.sale c.who a c.inventory t with
  | .yes => some true
  | .no => some false
  | _ => none

theorem established_iff (c t a b) : established c t a = some b ↔ Certain c t a b := by
  cases b
  · change _ ↔ Adults _ _ ∧ Complete _ _ _ _ ∧ NothingElse _ _ _ _
    rw [← negative_iff]
    unfold established
    cases power c.sale c.who a c.inventory t <;> decide
  · change _ ↔ Adults _ _ ∧ ¬ Witness _ _ _ _ .conflict ∧ Witness _ _ _ _ .yes
    rw [← positive_iff]
    unfold established
    cases power c.sale c.who a c.inventory t <;> decide


def filed (s : Sale) (p : Seller) (e : Appearance.Request) :=
  matchesExample s e.time && e.deal == s.file.deal && e.what.key == s.file.key &&
    e.what.farmer == s.farmer && e.what.speaker == s.name p &&
    decide (0 < e.what.own + e.what.represented)

def foreignDemand (c : Case) (e : Appearance.Request) (y : Nat) :=
  if e.what.represented = 0 then some 0 else
    (established c e.time .message).map (fun b => if b then min y e.what.represented else 0)


def demand (c : Case) (e : Appearance.Request) : Option (Nat × Option Nat) :=
  if filed c.sale c.who e then
    (portions c).map fun xy => (min xy.1 e.what.own, foreignDemand c e xy.2)
  else none

def Filed (c : Case) (e : Appearance.Request) :=
  Adults c.sale e.time ∧ e.deal = c.sale.file.deal ∧ e.what.key = c.sale.file.key ∧
  e.what.farmer = c.sale.farmer ∧ e.what.speaker = c.sale.name c.who ∧
    0 < e.what.own + e.what.represented

theorem demand_iff (c e u v) : demand c e = some (u,some v) ↔ Filed c e ∧
    ∃ x y, Shares c x y ∧ u = min x e.what.own ∧
      ((e.what.represented = 0 ∧ v = 0) ∨
       (0 < e.what.represented ∧ ∃ b, Certain c e.time .message b ∧
         v = if b then min y e.what.represented else 0)) := by
  have ok : filed c.sale c.who e = true ↔ Filed c e := by
    simp [filed,Filed,example_iff,and_assoc]
  have region (y : Nat) : foreignDemand c e y = some v ↔
      (e.what.represented = 0 ∧ v = 0) ∨ (0 < e.what.represented ∧
        ∃ b, Certain c e.time .message b ∧ v = if b then min y e.what.represented else 0) := by
    by_cases w : e.what.represented = 0
    · simp [foreignDemand,w,eq_comm]
    simp only [foreignDemand,w,if_false,false_and,false_or,Nat.pos_of_ne_zero w,
      true_and,Option.map_eq_some',established_iff]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  rw [←ok,demand]
  cases filed c.sale c.who e
  · simp
  simp only [if_true,true_and,Option.map_eq_some',Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,y⟩,k,m,n⟩
    exact ⟨x,y,(portions_iff ..).mp k,m.symm,(region y).mp n⟩
  · rintro ⟨x,y,k,m,n⟩
    exact ⟨(x,y),(portions_iff ..).mpr k,m.symm,(region y).mpr n⟩

def figures (face paid x y : Nat) (b : Bool) : Figures :=
  let cap := if b then x+y else x
  let a := settle cap paid
  ⟨x,cap,a.credited,a.extra,face-a.credited⟩



def pay (c : Case) (e : Cash) : Option Figures := do
  if !(c.sale.route c.who).direct e then none else
    let xy ← portions c
    let b ← established c e.time .accept
    some (figures c.sale.price e.what.units xy.1 xy.2 b)

def Posting (price paid x y : Nat) (b : Bool) (f : Figures) :=
  f.own = x ∧ f.allowed = (if b then x+y else x) ∧
    f.credited ≤ f.allowed ∧ f.credited + f.unassigned = paid ∧
    (f.credited = f.allowed ∨ f.unassigned = 0) ∧ f.credited + f.totalDue = price

theorem figures_iff (price paid x y b f) (h : x+y = price) :
    figures price paid x y b = f ↔ Posting price paid x y b f := by
  cases f
  cases b <;> simp [figures,settle,Posting] <;> omega

theorem pay_iff (c e f) : pay c e = some f ↔
    Qualifies (c.sale.route c.who) e ∧ ∃ x y b, Shares c x y ∧ Certain c e.time .accept b ∧
      Posting c.sale.price e.what.units x y b f := by
  simp only [pay,← direct_iff]
  cases (c.sale.route c.who).direct e
  · simp
  simp only [Bool.not_true, Bool.false_eq_true,if_false, true_and,bind,Option.bind_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨⟨x,y⟩,m,b,d,g⟩
    have h := (portions_iff ..).mp m
    exact ⟨x,y,b,h,(established_iff ..).mp d,(figures_iff _ _ _ _ _ _ (total h)).mp g⟩
  · rintro ⟨x,y,b,h,d,g⟩
    exact ⟨(x,y),(portions_iff ..).mpr h,b,(established_iff ..).mpr d,
      (figures_iff _ _ _ _ _ _ (total h)).mpr g⟩

theorem missing (c : Case) (e : Cash) (h : established c e.time .accept = none) :
    pay c e = none := by
  cases (c.sale.route c.who).direct e <;>
    simp [pay,h,bind,Option.bind] <;> split <;> simp_all



def misdirected (price paid : Nat) (f : Figures) := min price paid - f.credited

theorem threshold {c : Case} {e : Cash} {x y}
    (h : Shares c x y) (address : Qualifies (c.sale.route c.who) e)
    (absent : Certain c e.time .accept false) (f : Figures) :
    pay c e = some f ↔
      f.own = x ∧ f.allowed = x ∧ f.credited = min x e.what.units ∧
      f.unassigned = e.what.units - x ∧ f.totalDue = y + (x - e.what.units) ∧
      misdirected c.sale.price e.what.units f = min y (e.what.units-x) ∧
      (0 < misdirected c.sale.price e.what.units f ↔ x < e.what.units ∧ 0 < y) ∧
      f.unassigned = misdirected c.sale.price e.what.units f + (e.what.units - c.sale.price) := by
  have all := total h
  simp only [pay,(direct_iff ..).mpr address,(portions_iff ..).mpr h,
    (established_iff ..).mpr absent,Bool.not_true,Bool.false_eq_true,if_false,bind,
    Option.bind,Option.some.injEq]
  constructor
  · rintro rfl
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;>
      simp [misdirected,figures,settle] <;> omega
  · cases f
    rintro ⟨a,b,k,w,l,_⟩
    simp [figures,settle] at a b k w l ⊢
    omega

theorem entire {c : Case} {e : Cash} {x y}
    (h : Shares c x y) (address : Qualifies (c.sale.route c.who) e)
    (full : e.what.units = c.sale.price) (absent : Certain c e.time .accept false) :
    pay c e = some ⟨x,x,x,y,y⟩ := by
  have all := total h
  rw [threshold h address absent]
  simp [full,misdirected]
  omega

theorem withAuthority {c : Case} {e : Cash} {x y}
    (h : Shares c x y) (address : Qualifies (c.sale.route c.who) e)
    (present : Certain c e.time .accept true) (f : Figures) :
    pay c e = some f ↔
      f.own = x ∧ f.allowed = c.sale.price ∧ f.credited = min c.sale.price e.what.units ∧
      f.unassigned = e.what.units - c.sale.price ∧ f.totalDue = c.sale.price - e.what.units ∧
      misdirected c.sale.price e.what.units f = 0 := by
  cases f
  simp [pay,(direct_iff ..).mpr address,(portions_iff ..).mpr h,
    (established_iff ..).mpr present,bind,Option.bind,figures,settle,misdirected,total h]
  omega




theorem distribution {c : Case} {e : Cash} {x y b f} (h : Shares c x y)
    (p : Certain c e.time .accept b) (payment : pay c e = some f)
    (son : e.what.recipient = 21) (a : Mandate.Letter) (same : canReceive e.time a = b)
    (r : Mandate.Use) :
    r ∈ Mandate.options a ⟨y,x⟩ e ↔
      r.cash = e ∧ r.forSon ≤ f.own ∧ r.forFather ≤ f.allowed - f.own ∧
      r.forSon + r.forFather = f.credited ∧ r.extra = f.unassigned := by
  have address := (pay_iff ..).mp payment |>.1
  have eq : figures c.sale.price e.what.units x y b = f := by
    simpa [pay,(direct_iff ..).mpr address,(portions_iff ..).mpr h,
      (established_iff ..).mpr p,bind,Option.bind] using payment
  rw [Mandate.options_iff,←eq]
  cases b <;>
    simp [Mandate.Applied,Mandate.used,Mandate.capFather,Mandate.capSon,son,same,
      figures,settle] <;> intro _ <;> omega



theorem priceAlone {c : Case} {e : Cash} {x y}
    (h : Shares c x y) (pos : 0 < x ∧ 0 < y) (adults : Adults c.sale e.time)
    (address : Qualifies (c.sale.route c.who) e) (full : e.what.units = c.sale.price)
    (survey : Complete c.inventory .any (question c.sale c.who .accept) e.time)
    (noneOther : NothingElse c.inventory .any (question c.sale c.who .accept) e.time) :
    c.sale.name c.who ≠ c.sale.name c.who.other ∧
    power c.sale c.who .accept c.inventory e.time = .no ∧
    pay c e = some ⟨x,x,x,y,y⟩ ∧ 0 < x ∧ x < e.what.units ∧ 0 < y := by
  have all := total h
  exact ⟨(independent adults c.who).1,(negative_iff ..).mpr ⟨adults,survey,noneOther⟩,
    entire h address full ⟨adults,survey,noneOther⟩,pos.1,by omega,pos.2⟩



theorem aloneCanAsk {c : Case} {t : Moment} {x y} (a : Adults c.sale t)
    (s : Shares c x y) (pos : 0 < x) (uid : Key) :
    demand c ⟨uid,c.sale.file.deal,t,
      ⟨c.sale.file.key,c.sale.name c.who,c.sale.farmer,x,0⟩⟩ = some (x,some 0) := by
  apply (demand_iff ..).mpr
  exact ⟨⟨a,rfl,rfl,rfl,rfl,pos⟩,x,y,s,(Nat.min_self x).symm,.inl ⟨rfl,rfl⟩⟩



def scenarios (c : Case) (e : Cash) : List (Bool × Figures) :=
  if matchesExample c.sale e.time && (c.sale.route c.who).direct e then
    match portions c with
    | none => []
    | some (x,y) => (power c.sale c.who .accept c.inventory e.time).options.map
        fun b => (b,figures c.sale.price e.what.units x y b)
  else []

theorem scenarios_iff (c e b f) : (b,f) ∈ scenarios c e ↔
    Adults c.sale e.time ∧ Qualifies (c.sale.route c.who) e ∧
    (power c.sale c.who .accept c.inventory e.time).allows b = true ∧
    ∃ x y, Shares c x y ∧ Posting c.sale.price e.what.units x y b f := by
  have inMap (x y : Nat) : (b,f) ∈
      (power c.sale c.who .accept c.inventory e.time).options.map
        (fun z => (z,figures c.sale.price e.what.units x y z)) ↔
      (power c.sale c.who .accept c.inventory e.time).allows b = true ∧
        figures c.sale.price e.what.units x y b = f := by
    simp only [List.mem_map,Evidence.option_iff,Prod.mk.injEq]
    exact ⟨fun ⟨_,w,rfl,g⟩ => ⟨w,g⟩,fun ⟨w,g⟩ => ⟨b,w,rfl,g⟩⟩
  unfold scenarios
  split
  · next ok =>
    simp only [Bool.and_eq_true,example_iff,direct_iff] at ok
    simp only [ok.1,ok.2,true_and]
    cases m : portions c with
    | none => simp [← portions_iff,m]
    | some xy =>
      obtain ⟨x,y⟩ := xy
      rw [inMap,figures_iff _ _ _ _ _ _ (total ((portions_iff ..).mp m))]
      apply and_congr_right
      intro _
      constructor
      · exact fun k => ⟨x,y,(portions_iff ..).mp m,k⟩
      · rintro ⟨u,v,h,k⟩
        have eq := Option.some.inj (m.symm.trans ((portions_iff ..).mpr h))
        cases eq
        exact k
  · next no =>
    simp only [Bool.and_eq_true,example_iff,direct_iff] at no
    simp only [List.not_mem_nil,false_iff]
    exact fun h => no ⟨h.1,h.2.1⟩

end Dogma.Plural.Farm.ChildPrice
