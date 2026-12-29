import Dogma.ActualRankDistribution





set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Series
open Refund (Case)

def mixed (n d : Nat) := (n/d,n%d)

theorem mixed_iff {d : Nat} (hd : 0<d) (n q r : Nat) :
    mixed n d=(q,r) ↔ n=q*d+r ∧ r<d := by
  simp only [mixed,Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨by rw [Nat.mul_comm,Nat.div_add_mod],Nat.mod_lt _ hd⟩
  · rintro ⟨rfl,lt⟩
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,Nat.zero_add]
    exact ⟨rfl,rfl⟩


theorem remainder {t gross back d : Nat} (hd : 0<d) (eq : t+back*d=gross) :
    t/d+back=gross/d ∧ t%d=gross%d := by
  rw [←eq,Nat.add_mul_div_right _ _ hd,Nat.add_mul_mod_self_right]
  exact ⟨rfl,rfl⟩

theorem all_rows {x v a i r z m k t d}
    (h : answer x v a i=some (r,z,m,k,t,d)) (j : Person) :
    let c := effective x.c a
    let u := pool c (opening x r) m
    answer x v a j =
      if j ∈ c.form.header.members
      then some (r,z,m,kept c u j,unpaid c u j,d)
      else none := by
  obtain ⟨g,l,_,u,p,ok,rfl,_⟩ := (answer_iff ..).mp h
  have eq := (pool_iff ..).mpr p
  simp only [answer,(assess_iff ..).mpr g,(select_iff ..).mpr l,Option.bind,portion,
    eq,(valid_iff ..).mpr ok,Bool.true_and,decide_eq_true_eq]
  by_cases b : j ∈ (effective x.c a).form.header.members <;> simp [b]

def units (c : Case) (u : Pool) :=
  sum (fun z => unpaid c u z.who / u.divisor) c.form.parts

def residue (c : Case) (u : Pool) :=
  sum (fun z => unpaid c u z.who % u.divisor) c.form.parts

theorem decomposed (c u) :
    outstanding c u = units c u * u.divisor + residue c u := by
  unfold outstanding units residue
  rw [Nat.mul_comm,←timesSum,←distribute]
  apply sum_same
  exact fun z _ => (Nat.div_add_mod _ _).symm




theorem gap_iff (c u) (pos : 0<u.divisor) :
    units c u < outstanding c u / u.divisor ↔ u.divisor ≤ residue c u := by
  rw [decomposed,Nat.add_comm,Nat.add_mul_div_right _ _ pos]
  have w := Nat.le_div_iff_mul_le (x:=1) (y:=residue c u) pos
  rw [Nat.one_mul] at w
  omega



theorem vector_iff (xs : List Part) (cap : Person → Nat)
    (unique : EventKeys.Unique (xs.map Part.who)) (n : Nat) :
    (∃ f : Person → Nat, sum (fun z => f z.who) xs=n ∧
      ∀ j ∈ xs.map Part.who, f j ≤ cap j) ↔
    n ≤ sum (fun z => cap z.who) xs := by
  induction xs generalizing n with
  | nil =>
    simp [sum,eq_comm]
  | cons z zs ih =>
    cases unique with
    | add fresh tail =>
      constructor
      · rintro ⟨f,rfl,h⟩
        have k := (ih tail _).mp ⟨f,rfl,fun j w => h j (List.mem_cons_of_mem _ w)⟩
        exact Nat.add_le_add (h _ (List.mem_cons_self ..)) k
      · intro hn
        rw [sum] at hn
        obtain ⟨f,w,ok⟩ := (ih tail (n-cap z.who)).mpr (by omega)
        let g : Person → Nat := fun i => if i=z.who then min n (cap z.who) else f i
        have rest (j) (mem : j ∈ zs.map Part.who) : g j=f j := by
          have ne : j≠z.who := by intro e;subst j;exact fresh mem
          simp [g,ne]
        have t : sum (fun y => g y.who) zs=n-cap z.who :=
          (sum_same zs _ _ (fun y a => rest _ (List.mem_map.mpr ⟨y,a,rfl⟩))).trans w
        refine ⟨g,?_,?_⟩
        · rw [sum,t]
          simp only [g,if_true]
          omega
        · intro j k
          rcases List.mem_cons.mp k with eq|mem
          · simp [eq,g];omega
          · rw [rest j mem]
            exact ok j mem


def Collect (x : File) (v : Reading) (a : Pact) (r : Rule) (z : Promise.Result)
    (m : Method) (d q : Nat) :=
  ∃ f : Person → Nat, sum (fun p => f p.who) x.c.form.parts=q ∧
    ∀ j ∈ x.c.form.header.members, ∃ k t,
      answer x v a j=some (r,z,m,k,t,d) ∧ f j*d≤t

theorem collect_iff {x v a i r z m k t d}
    (h : answer x v a i=some (r,z,m,k,t,d)) (q) :
    Collect x v a r z m d q ↔
    units (effective x.c a) (pool (effective x.c a) (opening x r) m) ≥ q := by
  have p := parties ((answer_iff ..).mp h).1.1.1
  have hd := (conservation h).1
  have den := (conservation h).2.1
  have form : (effective x.c a).form=x.c.form := by cases a <;> rfl
  let c := effective x.c a
  let u := pool c (opening x r) m
  have vec := vector_iff x.c.form.parts (fun j => unpaid c u j / d) p.2.1 q
  rw [p.1] at vec
  unfold units
  rw [form,←den,ge_iff_le,←vec]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  apply forall_congr'
  intro mem
  have row := all_rows h j
  dsimp only at row
  rw [form,if_pos mem] at row
  simp only [row,Option.some.injEq,Prod.mk.injEq,true_and,Nat.le_div_iff_mul_le hd,
    c,u,and_true,and_assoc,exists_eq_left']
  exact ⟨fun ⟨_,_,_,e,b⟩ => e.symm ▸ b,fun b => ⟨_,_,rfl,rfl,b⟩⟩



def feasible (x : File) (v : Reading) (a : Pact) (n q : Nat) : Bool :=
  match assess x with
  | none => false
  | some (r,z) =>
    match select v a r z with
    | none => false
    | some m =>
      let c := effective x.c a
      let u := pool c (opening x r) m
      valid c m u && decide (q ≤ units c u ∧ n+q+received x.c ≤ expense x.c)

theorem feasible_iff {x v a i r z m k t d}
    (h : answer x v a i=some (r,z,m,k,t,d)) (n q) :
    feasible x v a n q=true ↔ Collect x v a r z m d q ∧ n+q+received x.c ≤ z.successor := by
  rw [collect_iff h]
  obtain ⟨g,l,_,u,p,ok,_,_⟩ := (answer_iff ..).mp h
  simp only [feasible,(assess_iff ..).mpr g,(select_iff ..).mpr l,(pool_iff ..).mpr p,
    (valid_iff ..).mpr ok,Bool.true_and,decide_eq_true_eq,g.2.2.1,ge_iff_le]


theorem feasible_spec (x v a n q) :
    feasible x v a n q=true ↔
    ∃ r z m k t d, answer x v a x.c.payer=some (r,z,m,k,t,d) ∧
      Collect x v a r z m d q ∧ n+q+received x.c ≤ z.successor := by
  constructor
  · intro yes
    cases g : assess x with
    | none => simp [feasible,g] at yes
    | some pair =>
      obtain ⟨r,z⟩ := pair
      cases l : select v a r z with
      | none => simp [feasible,g,l] at yes
      | some m =>
        have f := ((assess_iff ..).mp g).1
        have mem : x.c.payer ∈ (effective x.c a).form.header.members := by
          cases a <;> exact f.2.1.1
        have ok := yes
        simp only [feasible,g,l,Bool.and_eq_true] at ok
        let c := effective x.c a
        let u := pool c (opening x r) m
        have row : answer x v a x.c.payer=some (r,z,m,kept c u x.c.payer,unpaid c u x.c.payer,u.divisor) := by
          simp [answer,g,l,portion,ok.1,mem,c,u]
        exact ⟨r,z,m,_,_,_,row,(feasible_iff row n q).mp yes⟩
  · rintro ⟨_,_,_,_,_,_,row,c⟩
    exact (feasible_iff row n q).mpr c

theorem split_feasible {x y r} (s : Same x y) (hx : Ready x r) (hy : Ready y r)
    (joint : r≠.each) (h : Recut x.c.payer (events x.c) (events y.c))
    (v a n q) : feasible x v a n q=feasible y v a n q := by
  have e := (split_invariant s hx hy joint h).2
  apply Bool.eq_iff_iff.mpr
  simp only [feasible_spec,Collect,e,received,s.payer,s.form,s.cut,s.returns]

end Dogma.Personal.Team.Book.Account.PaymentRanks.Series
