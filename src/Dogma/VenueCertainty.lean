import Dogma.BankVenue
import Dogma.ResidualPlace


set_option autoImplicit false
namespace Dogma.Venue.Certainty

def same (b : Bond) (t : Moment) (xs : List Case) :=
  !xs.isEmpty && xs.all (fun c => c.claim == b && c.born == t)
def OneDebt (b : Bond) (t : Moment) (xs : List Case) :=
  xs ≠ [] ∧ ∀ c ∈ xs, c.claim=b ∧ c.born=t

theorem same_iff (b t xs) : same b t xs=true ↔ OneDebt b t xs := by
  cases xs <;> simp [same,OneDebt,List.all_eq_true,List.isEmpty]

def common (b : Bond) (t : Moment) (v : Voice) (m : Choice) (p : Bool)
    (xs : List Case) (a : Nat) :=
  same b t xs && xs.all fun c => (answers v m p c).any (· == a)

def certain (b : Bond) (t : Moment) (v : Voice) (m : Choice) (p : Bool)
    (xs : List Case) (a : Nat) :=
  common b t v m p xs a && (inquire v m p xs).all (· == a)

theorem common_iff (b t v m p xs a) :
    common b t v m p xs a=true ↔ OneDebt b t xs ∧ ∀ c ∈ xs, Legal v m p c a := by
  simp [common,same_iff,List.all_eq_true,List.any_eq_true,answers_iff]

theorem certain_iff (b t v m p xs a) :
    certain b t v m p xs a=true ↔ OneDebt b t xs ∧
      (∀ c ∈ xs, Legal v m p c a) ∧ (∀ c ∈ xs, ∀ u, Legal v m p c u → u=a) := by
  simp only [certain,Bool.and_eq_true,common_iff,List.all_eq_true,inquire_iff,beq_iff_eq,
    and_assoc]
  constructor
  · rintro ⟨w,k,y⟩
    exact ⟨w,k,fun c g u l => y u ⟨c,g,l⟩⟩
  · rintro ⟨w,k,y⟩
    exact ⟨w,k,fun u ⟨c,g,l⟩ => y c g u l⟩

theorem nonempty (b t v m p xs a) (h : common b t v m p xs a=true) :
    a ∈ inquire v m p xs := by
  obtain ⟨⟨ne,_⟩,all⟩ := (common_iff ..).mp h
  cases xs with
  | nil => exact False.elim (ne rfl)
  | cons c cs => exact (inquire_iff ..).mpr ⟨c,.head _,all _ (.head _)⟩

theorem unique (b t v m p xs a u) (h : certain b t v m p xs a=true)
    (j : common b t v m p xs u=true) : u=a := by
  obtain ⟨c,k,l⟩ := (inquire_iff ..).mp (nonempty _ _ _ _ _ _ _ j)
  exact ((certain_iff ..).mp h).2.2 c k u l

open Bank
def knownBank := via [Bank.a]
def noBank := via []
def twoSites := via [Bank.a,Bank.b]
def oneSite := via [Bank.a,{Bank.b with site:=33}]
def definite := certain knownBank.claim knownBank.born .quote .all false
def available := common knownBank.claim knownBank.born .quote .all false

theorem comparison :
    inquire .quote .all false [knownBank,noBank]=[33] ∧
    definite [knownBank] 33=true ∧ definite [knownBank,noBank] 33=false ∧
    available [knownBank,noBank] 33=false ∧
    available [knownBank,twoSites] 33=true ∧ definite [knownBank,twoSites] 33=false ∧
    definite [knownBank,oneSite] 33=true ∧
    definite [knownBank,{knownBank with born:=⟨2,2⟩}] 33=false ∧
    definite [knownBank,{knownBank with claim:={knownBank.claim with key:=8}}] 33=false ∧
    definite [] 33=false ∧ available [] 33=false := by decide

end Dogma.Venue.Certainty
