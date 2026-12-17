/- La fecha absoluta de corte no decrece. El resultado no usa
   exclusión de ciclos y permite distinguir dos visitas al mismo valor. -/
import PlazoHojas
namespace PlazoHojas
open Salidas VecinasPrefijo TerminalesHuella InversaHuellas TrasladoBajadas
open SelectorFinal (Vertical)
variable {a b x s t n m i j F k u : Nat}

theorem avanza (g : 0<a) : limite a≤limite (T a)+1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases z : a=1
    · rw [limite,if_pos (by omega)]
      omega
    by_cases v : a%2=0
    · exact Nat.le_of_eq (par g v)
    by_cases q : a%4=1
    · have y : T a=(3*a+1)/2 := Salidas.paso _ (by omega)
      rw [doble (by omega) q,par (by omega) (by omega : T a%2=0),
        Salidas.paso (x:=T a) ((3*a+1)/4) (by omega)]
      omega
    by_cases w : Vertical a
    · let b := a/2
      have e : a=2*b+1 := by unfold b; omega
      have f : b%2=1 := by omega
      have z : T a=2*T b+1 := by unfold T; split <;> split <;> omega
      rw [e] at w
      obtain ⟨r,k,m⟩ := mitad.mp w
      have p := finSiguiente f k
      have o : Vertical (2*T b+1) := mitad.mpr ⟨r,p,m⟩
      rw [z,e,vertical f (mitad.mpr ⟨_,k,m⟩)]
      have r0 := ih b (by omega) (by omega)
      by_cases j : T b%2=1
      · rw [vertical j o]
        omega
      have h : FinImpar (T b) (T b+1) := ⟨0,T b+1,by simp,by omega,by simp⟩
      have := unico p h
      have n : T b%4=2 := by omega
      rw [parVertical n]
      have u : T b<a := by unfold T; split <;> omega
      have t : T (T b)<a := by rw [Salidas.paso (x:=T b) (T b/2) (by omega)]; omega
      have r1 := ih (T b) u (positivo (by omega : 0<b) 1)
      have r2 := ih (T (T b)) t (positivo (by omega : 0<b) 2)
      omega
    exact sinVertical (by omega) w

theorem tiempo (g : 0<x) (p : i≤j) :
    i+limite (iterar i x)≤j+limite (iterar j x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc,sumar (i+k) 1]
    have h := avanza (positivo g (i+k))
    change i+limite (iterar i x)≤i+k+1+limite (T (iterar (i+k) x))
    omega

theorem cotaV (h : Vertical (2*b+1)) : limite b+1≤limite (2*b+1) := by
  by_cases f : b%2=1
  · exact Nat.le_of_eq (vertical f h).symm
  obtain ⟨r,k,m⟩ := mitad.mp h
  have p : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
  have := unico k p
  have v : b%4=2 := by omega
  rw [parVertical v]
  have l := avanza (by omega : 0<b)
  have u := avanza (positivo (by omega : 0<b) 1)
  change limite (T b)≤limite (T (T b))+1 at u
  omega

end PlazoHojas
#print axioms PlazoHojas.avanza
#print axioms PlazoHojas.tiempo
#print axioms PlazoHojas.cotaV
