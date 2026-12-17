/- Dos bloques con barrera en los extremos exteriores. La
   abundancia total cubre todos los cortes que cruzan la unión. -/
import LadoDenso
namespace DosLadosDensos
open Salidas PalabrasExcursion ProductoPalabras LadoDenso CuentaDensa
open ContraccionParidades
variable {n m a b k l x : Nat}

def Ambos (n w x : Nat) := Lado false n w x ∧ Lado true n w x

theorem estable (n w : Nat) : Estable n (Ambos n w) := by
  intro x u p
  exact ⟨LadoDenso.estable _ _ _ _ _ p.1,LadoDenso.estable _ _ _ _ _ p.2⟩

theorem entre {i : Nat} (u : i≤n) (p : cuenta n x=a) :
    cuenta i x≤a ∧ a+i≤cuenta i x+n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [suma] at p
  have := RelojMinimos.peso j (iterar i x)
  omega

theorem cubrir (p : Lado false n a x) (q : Lado true m b (iterar n x))
    (u : 2*(n+m)≤3*a+2*b) (v : 2*(n+m)≤2*a+3*b) :
    Ambos (n+m) (a+b) x := by
  have t : cuenta (n+m) x=a+b := by rw [suma,p.1,q.1]
  refine ⟨⟨t,?_⟩,⟨t,?_⟩⟩
  · intro i g
    rcases Nat.le_total i n with f|f
    · exact p.2 _ f
    change 2*i≤3*cuenta i x
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
    have := entre (by omega : j≤m) q.1
    rw [suma,p.1]
    omega
  intro i g
  change 2*(n+m-i)≤3*(a+b-cuenta i x)
  rcases Nat.le_total i n with f|f
  · have := entre f p.1
    have := RelojMinimos.peso i x
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
  have t : 2*(m-j)≤3*(b-cuenta j (iterar n x)) := q.2 j (by omega)
  rw [suma,p.1]
  omega

theorem doble (u : 2*(n+m)≤3*a+2*b) (v : 2*(n+m)≤2*a+3*b) :
    Bloque (n+m) (buenas n a*buenas m b) (Ambos (n+m) (a+b)) :=
  producto (realizar false n a) (LadoDenso.estable _ _ _) (realizar true m b)
    (fun _ p q => cubrir p q u v)

theorem pegar (p : Ambos n a x) (q : Ambos m b (iterar n x)) :
    Ambos (n+m) (a+b) x := by
  have t : cuenta (n+m) x=a+b := by rw [suma,p.1.1,q.1.1]
  have d : 2*n≤3*cuenta n x := p.1.2 n (by omega)
  have e : 2*m≤3*cuenta m (iterar n x) := q.1.2 m (by omega)
  rw [p.1.1] at d
  rw [q.1.1] at e
  refine ⟨⟨t,?_⟩,⟨t,?_⟩⟩
  · intro i g
    rcases Nat.le_total i n with f|f
    · exact p.1.2 _ f
    change 2*i≤3*cuenta i x
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
    have s : 2*j≤3*cuenta j (iterar n x) := q.1.2 j (by omega)
    rw [suma,p.1.1]
    omega
  intro i g
  change 2*(n+m-i)≤3*(a+b-cuenta i x)
  rcases Nat.le_total i n with f|f
  · have s : 2*(n-i)≤3*(a-cuenta i x) := p.2.2 i f
    have := entre f p.1.1
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le f
  have s : 2*(m-j)≤3*(b-cuenta j (iterar n x)) := q.2.2 j (by omega)
  rw [suma,p.1.1]
  omega

theorem lleno (p : cuenta n x=n) : Ambos n n x := by
  refine ⟨⟨p,?_⟩,⟨p,?_⟩⟩ <;> intro i g <;>
    have := entre g p <;> have := RelojMinimos.peso i x <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

end DosLadosDensos
#print axioms DosLadosDensos.cubrir
#print axioms DosLadosDensos.doble
#print axioms DosLadosDensos.pegar
#print axioms DosLadosDensos.lleno
