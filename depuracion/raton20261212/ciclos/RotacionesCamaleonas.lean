/- Dos fases del mismo ciclo. Sólo una orientación del desacuerdo puede
   aumentar la cota superior del cociente (y+1)/(x+1). -/
import BaseGiros
namespace Camaleonas
open Salidas TresUnos

def ventaja (x y : Nat) : Nat := if x%2=0 ∧ y%2=1 then 1 else 0

def ventajas : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,y => ventaja x y + ventajas n (T x) (T y)

def desacuerdos (n x y : Nat) := ventajas n x y + ventajas n y x

theorem ventaja_suma (i j x y : Nat) :
    ventajas (i+j) x y = ventajas i x y + ventajas j (iterar i x) (iterar i y) := by
  induction i generalizing x y with
  | zero => simp [ventajas,iterar]
  | succ i ih => rw [Nat.succ_add,ventajas,ih,ventajas,iterar,iterar,Nat.add_assoc]

theorem desacuerdos_suma (i j x y : Nat) :
    desacuerdos (i+j) x y = desacuerdos i x y + desacuerdos j (iterar i x) (iterar i y) := by
  unfold desacuerdos
  rw [ventaja_suma,ventaja_suma i j y x]
  omega

theorem ventaja_peso (n x y : Nat) :
    peso n x + ventajas n x y = peso n y + ventajas n y x := by
  induction n generalizing x y with
  | zero => simp [peso,ventajas]
  | succ n ih =>
    have := ih (T x) (T y)
    rw [peso,peso,ventajas,ventajas]
    unfold ventaja
    split <;> split <;> omega

theorem sin_discrepar {i x y : Nat} (h : desacuerdos i x y=0) :
    (2:Int)^i*((iterar i x:Int)-iterar i y) = (3:Int)^(peso i x)*((x:Int)-y) := by
  induction i generalizing x y with
  | zero => simp [peso,iterar]
  | succ i ih =>
    have hz : ventaja x y+ventaja y x+desacuerdos i (T x) (T y)=0 := by
      unfold desacuerdos at *
      rw [ventajas,ventajas] at h
      omega
    have hm : x%2=y%2 := by
      unfold ventaja at hz
      split at hz <;> split at hz <;> omega
    have ha : 2*((T x:Int)-T y)=(3:Int)^(x%2)*((x:Int)-y) := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with he|he <;>
        rw [he] <;> unfold T <;> simp only [Int.pow_zero,Int.pow_one] <;>
        split <;> split <;> omega
    rw [iterar,iterar,peso,Int.pow_succ',Int.mul_assoc,ih (x:=T x) (y:=T y) (by omega),
        Int.mul_left_comm 2,ha,Int.pow_add,Int.mul_assoc]

theorem igualdad_inicial {i x y : Nat} (hx : x<2^i) (hy : y<2^i)
    (h : desacuerdos i x y=0) : x=y := by
  have hd := Int.dvd_mul_right ((2:Int)^i) ((iterar i x:Int)-iterar i y)
  rw [sin_discrepar h] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at ht
  have ha := (Nat.Coprime.pow i (peso i x) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left ht
  have hz := Nat.eq_zero_of_dvd_of_lt ha (by omega)
  omega

theorem igualdad_final {i x y : Nat} (hx : iterar i x<3^(peso i x)) (hy : iterar i y<3^(peso i x))
    (h : desacuerdos i x y=0) : iterar i x=iterar i y := by
  have hd := Int.dvd_mul_right ((3:Int)^(peso i x)) ((x:Int)-y)
  rw [←sin_discrepar h] at hd
  have ht := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at ht
  have ha := (Nat.Coprime.pow (peso i x) i (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left ht
  have hz := Nat.eq_zero_of_dvd_of_lt ha (by omega)
  omega

theorem ventaja_un_paso {x y R : Nat} (hp : 0<R) (hr : y+1≤R*(x+1)) :
    T y+1 ≤ (3^(ventaja x y)*R)*(T x+1) := by
  have hm : 2*T x+2 = (if x%2=0 then x+2 else 3*(x+1)) := by
    unfold T
    split <;> omega
  have hn := Nat.mul_le_mul_left R (show x+1≤x+2 by omega)
  have ht := congrArg (fun a => R*a) hm
  rw [Nat.mul_add,Nat.mul_left_comm R 2] at ht
  by_cases he : x%2=0 <;> by_cases ho : y%2=1
  · have h : 2*T y+2=3*(y+1) := by unfold T; split <;> omega
    simp only [he,↓reduceIte] at ht
    simp only [ventaja,he,ho,and_self,↓reduceIte,Nat.pow_one,Nat.mul_assoc,Nat.mul_add] at *
    omega
  · have h : 2*T y+2=y+2 := by unfold T; split <;> omega
    simp only [he,↓reduceIte,Nat.mul_add,Nat.mul_one] at ht hr
    simp only [ventaja,ho,and_false,↓reduceIte,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  · have h : 2*T y+2=3*(y+1) := by unfold T; split <;> omega
    simp only [he,↓reduceIte,Nat.mul_left_comm R 3] at ht
    simp only [ventaja,he,false_and,↓reduceIte,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  · have h : 2*T y+2=y+2 := by unfold T; split <;> omega
    simp only [he,↓reduceIte,Nat.mul_left_comm R 3] at ht
    simp only [ventaja,he,false_and,↓reduceIte,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem ventaja_recorrido (n : Nat) {x y R : Nat} (hp : 0<R) (hr : y+1≤R*(x+1)) :
    iterar n y+1 ≤ (3^(ventajas n x y)*R)*(iterar n x+1) := by
  induction n generalizing x y R with
  | zero => simpa [iterar,ventajas] using hr
  | succ n ih =>
    have ht := ih (Nat.mul_pos (Nat.pow_pos (by decide)) hp) (ventaja_un_paso hp hr)
    rw [iterar,iterar,ventajas,Nat.add_comm (ventaja x y),Nat.pow_add,Nat.mul_assoc (3^_) (3^_)]
    exact ht

def sumaSitios : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x+sumaSitios n (T x)

theorem sitios_suma (i j x : Nat) :
    sumaSitios (i+j) x = sumaSitios i x+sumaSitios j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [sumaSitios,iterar]
  | succ i ih => rw [Nat.succ_add,sumaSitios,ih,sumaSitios,iterar,Nat.add_assoc]

theorem existe_orden {n x y : Nat} (hn : 0<n) (hs : sumaSitios n y≤sumaSitios n x) :
    ∃ i, i<n ∧ iterar i y≤iterar i x := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    by_cases h : y≤x
    · exact ⟨0,hn,h⟩
    rw [sumaSitios,sumaSitios] at hs
    have hn' : 0<n := by
      by_cases ht : n=0
      · simp [ht,sumaSitios] at hs
        omega
      omega
    obtain ⟨i,hi,hv⟩ := ih (x:=T x) (y:=T y) hn' (by omega)
    exact ⟨i+1,by omega,hv⟩

structure Rotacion (n x y : Nat) : Prop where
  longitud : 0<n
  vuelta : iterar n x=x
  giro : ∃ h, iterar h x=y
  distinta : x≠y

theorem vuelta_rotada {n x y : Nat} (hr : Rotacion n x y) : iterar n y=y := by
  obtain ⟨h,hh⟩ := hr.giro
  rw [←hh,←sumar,Nat.add_comm,sumar,hr.vuelta]

theorem paridad_rotacion {n x y : Nat} (hr : Rotacion n x y) :
    desacuerdos n x y = 2 * ventajas n x y := by
  obtain ⟨h,hh⟩ := hr.giro
  have hw := PasoGiro.producto_pesos h n x
  rw [hh,Nat.add_comm h n,PasoGiro.producto_pesos,hr.vuelta] at hw
  have ht := ventaja_peso n x y
  unfold desacuerdos
  omega

theorem cociente_rotacion {n x y : Nat} (hr : Rotacion n x y) :
    y+1 ≤ 3^(desacuerdos n x y/2)*(x+1) := by
  obtain ⟨h,hh⟩ := hr.giro
  have hw := sitios_suma h n x
  rw [hh,Nat.add_comm h n,sitios_suma,hr.vuelta] at hw
  obtain ⟨i,hi,hv⟩ := existe_orden (x:=x) (y:=y) hr.longitud (by omega)
  have ht := ventaja_recorrido (n-i) (R:=1) (by decide)
    (x:=iterar i x) (y:=iterar i y) (by omega)
  have hl : i+(n-i)=n := by omega
  have ha := ventaja_suma i (n-i) x y
  rw [hl] at ha
  rw [←sumar,←sumar,hl,hr.vuelta,vuelta_rotada hr,Nat.mul_one] at ht
  rw [paridad_rotacion hr]
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem girar_par {n x y : Nat} (hr : Rotacion n x y) (i : Nat) (hi : i≤n) :
    Rotacion n (iterar i x) (iterar i y) ∧
    desacuerdos n (iterar i x) (iterar i y)=desacuerdos n x y := by
  have hv := vuelta_rotada hr
  have hh := desacuerdos_suma i n x y
  rw [Nat.add_comm i n,desacuerdos_suma,hr.vuelta,hv] at hh
  refine ⟨⟨hr.longitud,?_,?_,?_⟩,by omega⟩
  · rw [←sumar,Nat.add_comm,sumar,hr.vuelta]
  · obtain ⟨h,hh⟩ := hr.giro
    exact ⟨h,by rw [←sumar,Nat.add_comm,sumar,hh]⟩
  intro he
  have ht := congrArg (iterar (n-i)) he
  rw [←sumar,←sumar,Nat.add_sub_of_le hi,hr.vuelta,hv] at ht
  exact hr.distinta ht

#print axioms sin_discrepar
#print axioms igualdad_inicial
#print axioms igualdad_final
#print axioms paridad_rotacion
#print axioms cociente_rotacion
#print axioms girar_par
end Camaleonas
