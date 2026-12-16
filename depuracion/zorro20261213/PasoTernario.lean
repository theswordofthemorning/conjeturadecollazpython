/- Al aumentar un dígito ternario, el presupuesto de pares a veces no crece. -/
import CierreFechas
namespace RamaImpar.Ternario
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 2600000
attribute [local irreducible] iterar peso T

def Testigo (n h k m j : Nat) :=
  0<m ∧ m<n ∧ iterar j m=iterar h n ∧ peso j m≤peso h n+k ∧
  2^j*3^(peso h n+k-peso j m)≤3^k*2^h

def Hay (n h k : Nat) := ∃ m j, Testigo n h k m j
def Margen (n h : Nat) := 8*(2^h*iterar h n)<9*(3^peso h n*n)

theorem nueve {n : Nat} (hp : 0<n) (h : Nat) : Hay n h 2 ↔ Directa n h :=
  (directaListo hp h).symm

theorem mas {n h k : Nat} (a : Hay n h k) : Hay n h (k+1) := by
  obtain ⟨m,j,p,l,e,w,c⟩ := a
  refine ⟨m,j,p,l,e,by omega,?_⟩
  rw [show peso h n+(k+1)-peso j m=(peso h n+k-peso j m)+1 by omega,
    Nat.pow_succ',Nat.pow_succ',Nat.mul_left_comm, Nat.mul_assoc 3]
  exact Nat.mul_le_mul_left _ c

theorem menos {n h k m j : Nat} (a : Testigo n h (k+1) m j)
    (w : peso j m≤peso h n+k) : Testigo n h k m j := by
  obtain ⟨p,l,e,_,c⟩ := a
  refine ⟨p,l,e,w,?_⟩
  rw [show peso h n+(k+1)-peso j m=(peso h n+k-peso j m)+1 by omega,
    Nat.pow_succ',Nat.pow_succ',Nat.mul_left_comm, Nat.mul_assoc 3] at c
  exact Nat.le_of_mul_le_mul_left c (by decide)

theorem quitar {m j p : Nat} (w : peso j m=p+1) :
    ∃ i u, i<j ∧ peso i u=p ∧ iterar i u=iterar j m := by
  induction j generalizing m with
  | zero => rw [peso] at w; omega
  | succ j ih =>
    rw [peso] at w
    rw [iterar]
    rcases Nat.mod_two_eq_zero_or_one m with e|e
    · obtain ⟨i,u,l,hu,v⟩ := ih (m:=T m) (by omega)
      exact ⟨i,u,by omega,hu,v⟩
    · exact ⟨j,T m,by omega,by omega,rfl⟩

theorem recorta {n h k d m j : Nat} (a : Testigo n h (k+1) m j)
    (b : j≤h+d+1) (u : 2^d≤3^k)
    (r : 2^d*(2^h*iterar h n)<3^k*(3^peso h n*n)) : Hay n h k := by
  by_cases z : peso j m≤peso h n+k
  · exact ⟨m,j,menos a z⟩
  obtain ⟨i,y,l,f,e⟩ := quitar (p:=peso h n+k) (m:=m) (j:=j)
    (by have := a.2.2.2.1; omega)
  rw [a.2.2.1] at e
  have c := Nat.pow_le_pow_right (by decide : 0<2) (show i≤h+d by omega)
  rw [Nat.add_comm h,Nat.pow_add] at c
  have g := Vigentes.pendiente i y
  rw [e,f,Nat.add_comm (peso h n),Nat.pow_add] at g
  have t := Nat.le_trans g (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_assoc (2^d)] at t
  have lt := Nat.lt_of_le_of_lt t r
  rw [←Nat.mul_assoc] at lt
  have p : 0<y := by
    apply Nat.pos_of_ne_zero
    intro ey
    have := iterarPos (Nat.lt_trans a.1 a.2.1) h
    rw [ey,ceroFijo] at e
    omega
  refine ⟨y,i,p,Nat.lt_of_mul_lt_mul_left lt,e,by omega,?_⟩
  rw [f,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  exact Nat.le_trans c (Nat.mul_le_mul_right _ u)

theorem reloj {n h k m j d : Nat} (a : Testigo n h k m j)
    (u : 3^k < 2^(d+1)) : j ≤ h+d := by
  apply Nat.le_of_not_gt
  intro e
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show d+1+h≤j by omega)
  rw [Nat.pow_add 2 (d+1)] at b
  have v := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u (Nat.two_pow_pos h)) b
  exact Nat.not_lt_of_ge a.2.2.2.2
    (Nat.lt_of_lt_of_le v (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))

theorem tres {n h : Nat} (r : Margen n h) : Hay n h 3 ↔ Hay n h 2 := by
  refine ⟨?_,mas⟩
  rintro ⟨m,j,a⟩
  exact recorta (d:=3) a (reloj (d:=4) a (by decide)) (by decide) r

theorem cinco {n h : Nat} (r : Margen n h) : Hay n h 5 ↔ Hay n h 4 := by
  refine ⟨?_,mas⟩
  rintro ⟨m,j,a⟩
  apply recorta (d:=6) a (reloj (d:=7) a (by decide)) (by decide)
  unfold Margen at r
  omega

theorem nueva {n h m j : Nat} (r : Margen n h) (z : ¬Hay n h 2)
    (a : Testigo n h 4 m j) : peso j m=peso h n+4 ∧ j=h+6 := by
  have no : ¬Hay n h 3 := fun e => z ((tres r).mp e)
  constructor
  · have w := a.2.2.2.1
    apply Classical.byContradiction
    intro ne
    exact no ⟨m,j,menos (k:=3) a (by omega)⟩
  · have l := reloj (d:=6) a (by decide)
    apply Classical.byContradiction
    intro ne
    apply no
    apply recorta (d:=4) a (by omega) (by decide)
    unfold Margen at r
    omega

#print axioms nueve
#print axioms tres
#print axioms cinco
#print axioms nueva
end RamaImpar.Ternario
