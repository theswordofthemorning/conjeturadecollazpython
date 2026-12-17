/- Una lista de clases incompatibles aporta a lo sumo una posición
   por argumento. Las posiciones, incluso si coinciden, se cuentan con repetición. -/
import TablasColaLazos
namespace CargaCola
abbrev Clase := Nat × Nat

def separa (a b : Clase) : Bool :=
  let d := Nat.gcd a.1 b.1
  a.2%d != b.2%d

def disjuntas : List Clase → Bool
  | [] => true
  | a::l => l.all (separa a) && disjuntas l

def recibe (k : Nat) (a : Clase) := k%a.1 == a.2%a.1

theorem excluye {a b : Clase} {k : Nat} (e : separa a b=true)
    (f : recibe k a=true) (g : recibe k b=true) : False := by
  have i := Nat.gcd_dvd_left a.1 b.1
  have j := Nat.gcd_dvd_right a.1 b.1
  simp only [recibe,beq_iff_eq] at f g
  have u := congrArg (fun t => t%(Nat.gcd a.1 b.1)) f
  have v := congrArg (fun t => t%(Nat.gcd a.1 b.1)) g
  simp only [Nat.mod_mod_of_dvd _ i] at u
  simp only [Nat.mod_mod_of_dvd _ j] at v
  simp [separa,u.symm.trans v] at e

theorem una {l : List Clase} (k : Nat) (e : disjuntas l=true) :
    (l.filter (recibe k)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [disjuntas,Bool.and_eq_true,List.all_eq_true] at e
    by_cases f : recibe k a=true
    · have t : l.filter (recibe k)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain ⟨h,g⟩ := List.mem_filter.mp hb
        exact excluye (e.1 b h) f g
      simp [List.filter,f,t]
    simpa [List.filter,f] using ih e.2

theorem carga {ls : List (List Clase)} (e : ls.all disjuntas=true) (k : Nat) :
    (ls.flatten.filter (recibe k)).length ≤ ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at e
    simp only [List.flatten_cons,List.filter_append,List.length_append,List.length_cons]
    have := una k e.1
    have := ih e.2
    omega

#print axioms excluye
#print axioms carga
end CargaCola
