/- En los 84 bloques iniciales basta el peso de las primeras 16 entradas
   para excluir los derechos, salvo el derecho 1 del primer paso. -/
import MarcaBloque
import DesviosLotes
import RamasCortas
import CortosLotes
namespace RamaImpar
open Salidas Reinicios
set_option maxHeartbeats 3100000
attribute [local irreducible] iterar peso T

theorem loteMarca {E i : Nat} (a : 4≤E) (l : E<84) (b : i<4) :
    pruebaDos E i (marca i)=true := by
  have f := cuatroHasta a l
  unfold pruebaCuatro at f
  simp only [Bool.and_eq_true] at f
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · exact f.1.1.1
  · exact f.1.1.2
  · exact f.1.2
  · exact f.2

theorem descartaLargo {E i a s q j m : Nat} (b : i<4) (t : 4≤E) (l : E<84)
    (r : a=1 ∨ a=2) (u : 1≤s) (v : CuentaBloque j m (13+3*E+i) (E+6))
    (x : 2^(4*E+i+1)*11*iterar j m+2^(4*E+i+1)*(3*marca i+11*(3-a))=
      3^(3*E+i+1)*(11*(3^s*q)+27)) : False := by
  have d : 3^(3*E+i+2) ∣ 11*(iterar j m+1)+(3*marca i+11*(2-a)) := by
    have g : Nat.Coprime (3^(3*E+i+2)) (2^(4*E+i+1)) :=
      ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
    apply g.dvd_of_dvd_mul_left
    rw [show 11*(iterar j m+1)+(3*marca i+11*(2-a))=
        11*iterar j m+(3*marca i+11*(3-a)) by omega,
        Nat.mul_add (2^(4*E+i+1)),←Nat.mul_assoc,x,
        show 3*E+i+2=3*E+i+1+1 by omega,Nat.pow_succ 3 (3*E+i+1)]
    apply Nat.mul_dvd_mul_left
    have h := Nat.dvd_trans (Nat.pow_dvd_pow 3 u) (Nat.dvd_mul_right (3^s) q)
    rw [Nat.pow_one] at h
    omega
  have g : FueraBloque (3*marca i+11*(2-a)) := by
    unfold marca FueraBloque
    split <;> try split
    all_goals try split
    all_goals omega
  have f := loteMarca t l b
  unfold pruebaDos at f
  dsimp only at f
  rw [Bool.and_eq_true] at f
  have p : cierraDesvio (3*E+i+2+(E+6)+1) (3*marca i+11*(2-a))
      (3*E+i+2) (13+3*E+i) (E+6)=true := by
    rcases r with rfl|rfl
    · simpa using f.2
    · simpa using f.1
  exact cierraCorrecto p v (by omega) g d

theorem derechosBloque {n s q E i a : Nat} (p : 11≤peso 16 n)
    (u : 1≤s) (f : iterar 16 n+1=2^s*q)
    (b : i<4) (l : E<84) (r : a=1 ∨ a=2) (z : E≠0 ∨ i≠0 ∨ a≠1)
    (d : 2^(4*(E+1)) ∣ 11*(iterar (16+s) n+1)+27) :
    let H := 16+s+(4*E+i+1)
    ¬Listo n H (peso H n+2+1) (3*iterar H n+a) := by
  dsimp only
  rintro ⟨m,j,_,_,y,w,c⟩
  have h := unos f
  rw [←Salidas.sumar] at h
  rw [Salidas.sumar (16+s)] at y
  have x := marcaDerecha r b d h y
  have v : peso (16+s+(4*E+i+1)) n=peso 16 n+s+(3*E+i) := by
    rw [sumaPesos,(marcaBloque b d).1,sumaPesos,
       pesoUnos (show 2^s ∣ iterar 16 n+1 from ⟨_,f⟩)]
  rw [v] at w c
  have t : j≤peso j m+(E+6) := by
    have h1 := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3)
      (peso 16 n+s+(3*E+i)+2+1-peso j m))) c
    rw [←Nat.pow_add] at h1
    apply Nat.le_of_not_gt
    intro no
    have h2 := Nat.pow_le_pow_right (n:=2) (by decide)
      (show 16+s+(4*E+i+1)+4≤j+(peso 16 n+s+(3*E+i)+2+1-peso j m) by omega)
    rw [Nat.pow_add 2 _ 4] at h2
    have := Nat.two_pow_pos (16+s+(4*E+i+1))
    omega
  by_cases g : E<4
  · have l1 := List.all_eq_true.mp (cortosListos (s:=min s 5) (by omega) (by omega) g)
      i (List.mem_range.mpr b)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at l1
    have l2 : cubreCorto (min s 5) E i a=true := by
      rcases r with rfl|rfl
      · exact l1.1.resolve_left (by omega)
      · exact l1.2
    exact cortoCorrecto l2 t (alturaDerecha w c (by omega) (by omega)) p f x
  · have b1 := alturaDerecha (v:=13+3*E+i) (b:=13+3*E+i+(E+6)) w c (by omega) (by omega)
    rw [Nat.mul_comm (3^peso j m)] at b1
    exact descartaLargo b (by omega) l r u ⟨t,b1⟩ x

#print axioms loteMarca
#print axioms descartaLargo
#print axioms derechosBloque
end RamaImpar
