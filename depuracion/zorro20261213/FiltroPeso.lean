/- El corte y los dos extremos por debajo del índice se leen a partir
   del peso ajustado, la fecha y el residuo módulo 81. -/
import SalidaLevantada
namespace FiltroPeso
open Salidas TresUnos EntradaDirecta HuellaPrefijo InduccionVecinas SeparacionDoble

def Tipo (k a e : Nat) := (e=0 ∧ a=9*k+2) ∨ (e=2 ∧ a=81*k+20)

def Salida (k z : Nat) :=
  2*(z+1)≤9*k+2 ∨ (z%9=2 ∧ z<9*k+2) ∨ (z%81=20 ∧ z<81*k+20)

def Prueba (i p z : Nat) :=
  2*3^p<2^i ∨ (z%9=2 ∧ 3^p<2^i) ∨ (z%81=20 ∧ 3^p<9*2^i)

def Real (k a H : Nat) := ∃ i, i≤H ∧ Salida k (iterar i a)
def Simbolica (e a H : Nat) :=
    ∃ i, i≤H ∧ Prueba i (peso i a+e) (iterar i a%81)

theorem datos {k a e : Nat} (h : Tipo k a e) :
    3^e*(9*k+2)<a+1 ∧ a≤3^e*(9*k+2+1) ∧ e≤2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem modular (i p z : Nat) : Prueba i p (z%81) ↔ Prueba i p z := by
  unfold Prueba
  rw [Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]

theorem necesaria {k a e i : Nat} (h : Tipo k a e)
    (s : Salida k (iterar i a)) : Prueba i (peso i a+e) (iterar i a) := by
  have u := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (datos h).1
      (Nat.pow_pos (by decide : 0<3) (n:=peso i a))) (techo i a)
  rw [← Nat.mul_assoc,← Nat.pow_add] at u
  rcases s with l|⟨r,l⟩|⟨r,l⟩
  · left
    apply Nat.lt_of_mul_lt_mul_right (a:=9*k+2)
    rw [Nat.mul_assoc]
    have v := Nat.mul_le_mul_left (2^i) l
    rw [Nat.mul_left_comm] at v
    omega
  · exact Or.inr (Or.inl ⟨r,Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le u
      (Nat.mul_le_mul_left _ (show iterar i a+1≤9*k+2 by omega)))⟩)
  refine Or.inr (Or.inr ⟨r,?_⟩)
  have w : iterar i a+1 ≤ 9*(9*k+2) := by omega
  have c := Nat.lt_of_lt_of_le u (Nat.mul_le_mul_left (2^i) w)
  rw [Nat.mul_left_comm,← Nat.mul_assoc 9] at c
  exact Nat.lt_of_mul_lt_mul_right c

theorem separa {p f i j : Nat} (l : p≤402) (g : i≤j)
    (r : 2^i*3^p<2^j*3^f) : 3000000*(2^i*3^p)<2999000*(2^j*3^f) := by
  apply Nat.lt_of_not_ge
  intro n
  have z := minimo g l (r:=f) ⟨by omega,n⟩
  rw [z.1,z.2] at r
  omega

theorem margen {k a e i : Nat} (g : 1048576≤k) (h : Tipo k a e) (u : i≤400)
    (v : ∀ j, j≤i → 1000000≤iterar j a) :
    2999000*2^i*(iterar i a+1) ≤ 3000000*3^(peso i a+e)*(9*k+2) := by
  have l := v i (Nat.le_refl i)
  have p := SincroniaDoble.cuantos a i
  have s : 2999400*(iterar i a+1) ≤ (3000000-peso i a)*iterar i a := by
    have := Nat.mul_le_mul_right (iterar i a)
      (show 2999600≤3000000-peso i a by omega)
    omega
  have c := Nat.le_trans (Nat.mul_le_mul_left (2^i) s) (cota v)
  have t := Nat.le_trans c (Nat.mul_le_mul_left 3000000
    (Nat.mul_le_mul_left (3^peso i a) (datos h).2.1))
  have b : 2999000*(9*k+2+1)≤2999400*(9*k+2) := by omega
  have m := Nat.mul_le_mul_left (3000000*3^(peso i a+e)) b
  have n := Nat.mul_le_mul_left 2999000 t
  rw [Nat.pow_add] at m ⊢
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2999400)
  calc
    _ = 2999000*(2^i*(2999400*(iterar i a+1))) := by
      rw [Nat.mul_assoc 2999000,Nat.mul_left_comm 2999400,Nat.mul_left_comm 2999400]
    _ ≤ _ := n
    _ = (3000000*(3^peso i a*3^e))*(2999000*(9*k+2+1)) := by
      rw [← Nat.mul_assoc (3^peso i a),← Nat.mul_assoc 3000000,Nat.mul_left_comm 2999000]
    _ ≤ _ := m
    _ = _ := by rw [Nat.mul_left_comm 2999400]

theorem suficiente {k a e i : Nat} (g : 1048576≤k) (h : Tipo k a e) (u : i≤400)
    (v : ∀ j, j≤i → 1000000≤iterar j a)
    (s : Prueba i (peso i a+e) (iterar i a)) : Salida k (iterar i a) := by
  have d := margen g h u v
  have l : peso i a+e≤402 := Nat.le_trans
    (Nat.add_le_add (SincroniaDoble.cuantos a i) (datos h).2.2) (by omega)
  rcases s with r|⟨b,r⟩|⟨b,r⟩
  · have q := separa (i:=1) (j:=i) (f:=0) l (by
      have := Nat.pow_pos (n:=peso i a+e) (by decide : 0<3)
      cases i <;> omega) (by simpa using r)
    rw [Nat.pow_one,Nat.pow_zero,Nat.mul_one,Nat.mul_left_comm 3000000] at q
    have p := Nat.mul_lt_mul_of_pos_right q (show 0<9*k+2 by omega)
    rw [Nat.mul_assoc 2] at p
    left
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0<2999000)
      (Nat.pow_pos (n:=i) (by decide : 0<2)))
    rw [Nat.mul_left_comm _ 2]
    omega
  · have q := separa (i:=0) (j:=i) (f:=0) l (by omega) (by simpa using r)
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at q
    have p := Nat.mul_lt_mul_of_pos_right q (show 0<9*k+2 by omega)
    have a1 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt d p)
    exact Or.inr (Or.inl ⟨b,by omega⟩)
  have q := separa (i:=0) (j:=i) (f:=2) l (by omega) (by
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_comm (2^i)]; exact r)
  rw [Nat.pow_zero,Nat.one_mul,← Nat.mul_assoc 2999000] at q
  have p := Nat.mul_lt_mul_of_pos_right q (show 0<9*k+2 by omega)
  rw [Nat.mul_assoc (2999000*2^i)] at p
  have a1 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt d p)
  exact Or.inr (Or.inr ⟨b,by omega⟩)

theorem directa {k a e H : Nat} (h : Tipo k a e) (s : Real k a H) : Simbolica e a H := by
  obtain ⟨i,l,t⟩ := s
  exact ⟨i,l,(modular ..).mpr (necesaria h t)⟩

theorem exacta {k a e H : Nat} (g : 1048576≤k) (h : Tipo k a e) (w : H≤400) :
    Real k a H ↔ Simbolica e a H := by
  refine ⟨directa h,?_⟩
  rintro ⟨i,r,s⟩
  by_cases b : Real k a H
  · exact b
  have v : ∀ j, j≤i → 1000000≤iterar j a := by
    intro j z
    have u : ¬2*(iterar j a+1)≤9*k+2 := fun p => b ⟨j,by omega,Or.inl p⟩
    omega
  exact ⟨i,r,suficiente g h (by omega) v ((modular ..).mp s)⟩

theorem apoyo {k a e H : Nat} (h : Tipo k a e) (s : Real k a H) : Apoyada k H a := by
  obtain ⟨i,l,t⟩ := s
  have u : RaicesGrafo.Lado k a := by unfold Tipo at h; unfold RaicesGrafo.Lado; omega
  have w : ∀ m, m<k → RaicesGrafo.Lado m (iterar i a) → Apoyada k H a := by
    intro m r p
    exact ⟨m,iterar i a,r,p,iterar i a,⟨i,l,base _⟩,0,by omega,base _⟩
  rcases t with q|⟨b,q⟩|⟨b,q⟩
  · exact corte u l q
  · exact w (iterar i a/9) (by omega) (Or.inl (by omega))
  exact w (iterar i a/81) (by omega) (Or.inr (by omega))

#print axioms datos
#print axioms modular
#print axioms necesaria
#print axioms separa
#print axioms margen
#print axioms suficiente
#print axioms directa
#print axioms exacta
#print axioms apoyo
end FiltroPeso
