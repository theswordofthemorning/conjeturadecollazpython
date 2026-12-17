/- El selector final avanza con T y al remontar cualquier bajada.
   Un único extremo en la última fecha domina la huella completa. -/
import SelectorFinal
namespace SelectorFinal
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal InversaHuellas
open TrasladoBajadas
variable {a b x s t n m i j F : Nat}

theorem igual (e : a=b) : Alcanza a b := ⟨0,by rw [e]; exact mismo _⟩

theorem avanza (g : 0<a) : Alcanza (ult a) (ult (T a)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases v : a%2=0
    · exact igual (by rw [Salidas.paso (x:=a) (a/2) (by omega)]; exact par v)
    by_cases q : a%4=1
    · have y : T a=(3*a+1)/2 := Salidas.paso _ (by omega)
      exact igual (by rw [y,par (by omega : (3*a+1)/2%2=0),
        show (3*a+1)/2/2=(3*a+1)/4 by omega]; exact doble q)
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
        exact r0
      have h : FinImpar (T b) (T b+1) := ⟨0,T b+1,by simp,by omega,by simp⟩
      have := unico p h
      have n : T b%4=2 := by omega
      rw [verticalPar n]
      have u : T b<a := by unfold T; split <;> omega
      have t : T (T b)<a := by rw [Salidas.paso (x:=T b) (T b/2) (by omega)]; omega
      have r1 := ih (T b) u (positivo (by omega : 0<b) 1)
      have r2 := ih (T (T b)) t (positivo (by omega : 0<b) 2)
      exact trans (positivoUlt (by omega)) r0
        (trans (positivoUlt (positivo (by omega : 0<b) 1)) r1 r2)
    obtain ⟨i,u⟩ := retrocede (by omega) w
    refine ⟨i+1,?_⟩
    rw [sumar i 1,u]
    exact (hoja (positivo g 1)).1

theorem sube (g : 0<a) (q : Baja a b) : Alcanza (ult b) (ult a) := by
  have h := (menor g q).1
  rcases q with ⟨p,rfl⟩|⟨_,p,w⟩|⟨p,w⟩|⟨_,p,w,z⟩
  · exact igual (par p).symm
  · exact igual (by rw [doble p,show (3*a+1)/4=b by omega])
  · rw [show a=T b by exact (Salidas.paso _ (by omega)).symm]
    exact avanza h
  have e : a=2*b+1 := by omega
  subst a
  by_cases j : b%2=1
  · exact igual (vertical j z).symm
  obtain ⟨F,k,m⟩ := mitad.mp z
  have o : FinImpar b (b+1) := ⟨0,b+1,by simp,by omega,by simp⟩
  have := unico k o
  rw [verticalPar (by omega : b%4=2)]
  exact trans (positivoUlt h) (avanza h) (avanza (positivo h 1))

theorem ruta (g : 0<a) (q : Ruta a b) : Alcanza (ult b) (ult a) := by
  obtain ⟨_,p⟩ := q
  induction p with
  | fin => exact igual rfl
  | paso w v ih =>
    have h := (menor g w).1
    exact trans (positivoUlt (cota h v).1) (ih h) (sube g w)

theorem tiempo (g : 0<x) (p : i≤j) : Alcanza (ult (iterar i x)) (ult (iterar j x)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction k with
  | zero => exact igual rfl
  | succ k ih =>
    rw [← Nat.add_assoc,sumar (i+k) 1]
    exact trans (positivoUlt (positivo g i)) ih (avanza (positivo g (i+k)))

theorem extremo (g : 0<x) (p : Hojas j x s) : Alcanza s (ult (iterar j x)) := by
  obtain ⟨i,h,u,v⟩ := p
  have o := (cota (positivo g i) (Classical.choose_spec u)).1
  have w := ruta (positivo g i) u
  rw [fija o v] at w
  exact trans o w (tiempo g h)

end SelectorFinal
#print axioms SelectorFinal.avanza
#print axioms SelectorFinal.sube
#print axioms SelectorFinal.extremo
